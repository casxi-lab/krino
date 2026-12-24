/-! The output of `#eval` and `#reduce`: numbers, text and lists. -/

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

#eval (List.range 10).map fib
#eval 10 ^ 40 / 3
#eval (-7 : Int) / 2
#eval "κρίνω".length
#eval s!"{"κρίνω"} has {"κρίνω".utf8ByteSize} bytes"
#eval IO.println "one line"
#reduce fib 7
