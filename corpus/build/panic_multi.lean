@[noinline] def triggerPanic (i : Nat) : Nat :=
  panic! s!"sample_panic_{i}"

def main (args : List String) : IO Unit := do
  let (mode, countStr) := match args with
    | [] => ("panic", "2")
    | [m] => (m, "2")
    | m :: c :: _ => (m, c)
  let count := countStr.toNat?.getD 2
  for i in [:count] do
    let v := triggerPanic i
    IO.println s!"step={i} val={v}"
  if mode == "oob" || mode == "both" then
    let arr : Array Nat := #[10, 20]
    let oobVal := arr[count + 5]!
    IO.println s!"oob={oobVal}"
