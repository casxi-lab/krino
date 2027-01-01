def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def main (args : List String) : IO Unit := do
  IO.println s!"fib(10)={fib 10}"
  IO.println s!"args=[{String.intercalate "," args}]"
