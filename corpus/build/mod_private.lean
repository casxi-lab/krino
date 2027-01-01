module

private def helper (n : Nat) : Nat := n + 1

public def main (args : List String) : IO UInt32 := do
  IO.println s!"mod_helper={helper 40} args={args}"
  pure 5
