def main : IO Unit := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  IO.print s!"stdin:{input}"
