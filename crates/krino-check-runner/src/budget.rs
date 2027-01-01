//! Named per-checker resource budgets, stream caps, and `krino-job` conversion.

use std::error::Error;
use std::fmt;

use krino_check::checker::CheckerKind;
use krino_job::{BudgetError, JobBudget};

/// Default per-stream capture ceiling for checker stdout and stderr (64 KiB).
pub const DEFAULT_STREAM_CAP_BYTES: usize = 64 * 1024;
/// Maximum serialized byte size accepted for a worker JSON result file (192 KiB).
pub const MAX_WORKER_RESULT_BYTES: usize = 192 * 1024;
/// Default cooperative stop grace window before forced termination (500 ms).
pub const DEFAULT_GRACE_PERIOD_NS: u64 = 500_000_000;
/// Default per-checker elapsed time limit measured by the injected clock (30 s).
pub const DEFAULT_TIME_LIMIT_NS: u64 = 30_000_000_000;

/// Default `con-ron` concurrency (`--jobs=1`, configurable `>= 1`).
pub const CON_RON_DEFAULT_JOBS: u32 = 1;
/// Default `con-ron` soft memory threshold (384 MiB).
pub const CON_RON_DEFAULT_MEMORY_SOFT_BYTES: u64 = 384 * 1024 * 1024;
/// Default `con-ron` hard memory limit (512 MiB).
pub const CON_RON_DEFAULT_MEMORY_HARD_BYTES: u64 = 512 * 1024 * 1024;

/// Pinned `leanchecker-paranoid` thread count (`LEAN_NUM_THREADS=1`).
pub const PARANOID_DEFAULT_THREADS: u32 = 1;
/// Default `leanchecker-paranoid` soft memory threshold (192 MiB).
pub const PARANOID_DEFAULT_MEMORY_SOFT_BYTES: u64 = 192 * 1024 * 1024;
/// Default `leanchecker-paranoid` hard memory limit (256 MiB).
pub const PARANOID_DEFAULT_MEMORY_HARD_BYTES: u64 = 256 * 1024 * 1024;

/// Validation error returned when a [`CheckerBudget`] or [`DualCheckBudgets`] is invalid.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CheckerBudgetError {
    JobBudget(BudgetError),
    UnsupportedParanoidParallelism(u32),
    StdoutCapTooLarge { cap: usize, max: usize },
    StderrCapTooLarge { cap: usize, max: usize },
}

impl fmt::Display for CheckerBudgetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::JobBudget(err) => err.fmt(f),
            Self::UnsupportedParanoidParallelism(p) => {
                write!(f, "leanchecker-paranoid requires parallelism == 1, got {p}")
            }
            Self::StdoutCapTooLarge { cap, max } => {
                write!(f, "stdout cap {cap} exceeds maximum {max} bytes")
            }
            Self::StderrCapTooLarge { cap, max } => {
                write!(f, "stderr cap {cap} exceeds maximum {max} bytes")
            }
        }
    }
}
impl Error for CheckerBudgetError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::JobBudget(err) => Some(err),
            _ => None,
        }
    }
}
impl From<BudgetError> for CheckerBudgetError {
    fn from(err: BudgetError) -> Self {
        Self::JobBudget(err)
    }
}

/// Resource and stream-capture budget for a single proof checker invocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CheckerBudget {
    pub parallelism: u32,
    pub time_limit_ns: Option<u64>,
    pub grace_period_ns: u64,
    pub memory_soft_bytes: Option<u64>,
    pub memory_hard_bytes: Option<u64>,
    pub stdout_cap_bytes: usize,
    pub stderr_cap_bytes: usize,
}

impl CheckerBudget {
    /// Host default for `con-ron`: `--jobs=1`, 30 s, 384/512 MiB, 64/64 KiB.
    pub const fn con_ron_default() -> Self {
        Self::named(
            CON_RON_DEFAULT_JOBS,
            CON_RON_DEFAULT_MEMORY_SOFT_BYTES,
            CON_RON_DEFAULT_MEMORY_HARD_BYTES,
        )
    }
    /// Host default for `leanchecker-paranoid`: `LEAN_NUM_THREADS=1`, 30 s, 192/256 MiB, 64/64 KiB.
    pub const fn leanchecker_paranoid_default() -> Self {
        Self::named(
            PARANOID_DEFAULT_THREADS,
            PARANOID_DEFAULT_MEMORY_SOFT_BYTES,
            PARANOID_DEFAULT_MEMORY_HARD_BYTES,
        )
    }
    const fn named(parallelism: u32, soft: u64, hard: u64) -> Self {
        Self {
            parallelism,
            time_limit_ns: Some(DEFAULT_TIME_LIMIT_NS),
            grace_period_ns: DEFAULT_GRACE_PERIOD_NS,
            memory_soft_bytes: Some(soft),
            memory_hard_bytes: Some(hard),
            stdout_cap_bytes: DEFAULT_STREAM_CAP_BYTES,
            stderr_cap_bytes: DEFAULT_STREAM_CAP_BYTES,
        }
    }

    /// Returns the named default budget for `checker`.
    pub const fn default_for(checker: CheckerKind) -> Self {
        match checker {
            CheckerKind::ConRon => Self::con_ron_default(),
            CheckerKind::LeanCheckerParanoid => Self::leanchecker_paranoid_default(),
        }
    }

    pub const fn with_parallelism(mut self, parallelism: u32) -> Self {
        self.parallelism = parallelism;
        self
    }
    pub const fn with_time_limit_ns(mut self, time_limit_ns: Option<u64>) -> Self {
        self.time_limit_ns = time_limit_ns;
        self
    }
    pub const fn with_grace_period_ns(mut self, grace_period_ns: u64) -> Self {
        self.grace_period_ns = grace_period_ns;
        self
    }
    pub const fn with_memory_limits(mut self, soft: Option<u64>, hard: Option<u64>) -> Self {
        self.memory_soft_bytes = soft;
        self.memory_hard_bytes = hard;
        self
    }
    pub const fn with_stream_caps(mut self, stdout_cap: usize, stderr_cap: usize) -> Self {
        self.stdout_cap_bytes = stdout_cap;
        self.stderr_cap_bytes = stderr_cap;
        self
    }

    /// Validates this budget for `checker` and converts it into a [`JobBudget`].
    pub const fn to_job_budget(
        &self,
        checker: CheckerKind,
    ) -> Result<JobBudget, CheckerBudgetError> {
        if let CheckerKind::LeanCheckerParanoid = checker
            && self.parallelism != PARANOID_DEFAULT_THREADS
        {
            return Err(CheckerBudgetError::UnsupportedParanoidParallelism(
                self.parallelism,
            ));
        }
        if self.stdout_cap_bytes > DEFAULT_STREAM_CAP_BYTES {
            return Err(CheckerBudgetError::StdoutCapTooLarge {
                cap: self.stdout_cap_bytes,
                max: DEFAULT_STREAM_CAP_BYTES,
            });
        }
        if self.stderr_cap_bytes > DEFAULT_STREAM_CAP_BYTES {
            return Err(CheckerBudgetError::StderrCapTooLarge {
                cap: self.stderr_cap_bytes,
                max: DEFAULT_STREAM_CAP_BYTES,
            });
        }
        let jb = JobBudget::new(self.parallelism, self.grace_period_ns)
            .with_time_limit_ns(self.time_limit_ns)
            .with_memory_limits(self.memory_soft_bytes, self.memory_hard_bytes);
        match jb.validate() {
            Ok(()) => Ok(jb),
            Err(err) => Err(CheckerBudgetError::JobBudget(err)),
        }
    }
}

/// Pair of per-checker budgets used by a serial dual-checker run.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DualCheckBudgets {
    pub con_ron: CheckerBudget,
    pub leanchecker_paranoid: CheckerBudget,
}

impl Default for DualCheckBudgets {
    fn default() -> Self {
        Self {
            con_ron: CheckerBudget::con_ron_default(),
            leanchecker_paranoid: CheckerBudget::leanchecker_paranoid_default(),
        }
    }
}

impl DualCheckBudgets {
    /// Validates both per-checker budgets.
    pub const fn validate(&self) -> Result<(), CheckerBudgetError> {
        if let Err(err) = self.con_ron.to_job_budget(CheckerKind::ConRon) {
            return Err(err);
        }
        if let Err(err) = self
            .leanchecker_paranoid
            .to_job_budget(CheckerKind::LeanCheckerParanoid)
        {
            return Err(err);
        }
        Ok(())
    }
}
