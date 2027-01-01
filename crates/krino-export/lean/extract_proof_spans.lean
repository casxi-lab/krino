import Lean

open Lean Elab Command

private partial def hasPrivateModifier (mods : Syntax) : Bool :=
  if mods.getKind == ``Lean.Parser.Command.private then
    true
  else
    mods.getArgs.any hasPrivateModifier

private def resolveDeclName (env : Environment) (currNs : Name) (rawId : Name) (isPriv : Bool) : Name :=
  let base :=
    if rawId.getRoot == `_root_ then
      rawId.replacePrefix `_root_ Name.anonymous
    else
      currNs ++ rawId
  if isPriv then
    mkPrivateName env base
  else
    base

private partial def collectDeclNodes (stx : Syntax) : Array Syntax :=
  if stx.getKind == ``Lean.Parser.Command.declaration then
    #[stx]
  else if stx.getKind == ``Lean.Parser.Command.mutual then
    if stx.getNumArgs >= 2 then
      stx[1].getArgs.foldl (fun acc arg => acc ++ collectDeclNodes arg) #[]
    else
      #[]
  else if stx.getKind == ``Lean.Parser.Command.in then
    if stx.getNumArgs >= 3 then
      collectDeclNodes stx[2]
    else
      #[]
  else
    #[]

private def jsonEscape (s : String) : String :=
  Id.run do
    let mut out := "\""
    for c in s.toList do
      match c with
      | '"'  => out := out ++ "\\\""
      | '\\' => out := out ++ "\\\\"
      | '\n' => out := out ++ "\\n"
      | '\r' => out := out ++ "\\r"
      | '\t' => out := out ++ "\\t"
      | _ =>
        let code := c.toNat
        if code < 0x20 then
          let hex := Nat.toDigits 16 code
          let pad := List.replicate (4 - hex.length) '0'
          out := out ++ "\\u" ++ String.ofList (pad ++ hex)
        else
          out := out.push c
    out := out.push '"'
    return out

private def formatSpanJson (entries : Array (String × Nat × Nat)) : String :=
  let items := entries.toList.map fun (name, s, e) =>
    s!"\{\"name\":{jsonEscape name},\"start\":{s},\"end\":{e}}"
  "{\"theorems\":[" ++ String.intercalate "," items ++ "]}\n"

def main (args : List String) : IO UInt32 := do
  let (head, tail) := args.span (· != "--")
  let targets := match tail with
    | "--" :: ts => ts
    | _ => []
  let [modNameStr, srcPath, outPath, maxHbStr] := head
    | do
      IO.eprintln "usage: extract_proof_spans.lean <module> <source> <out-json> <max-heartbeats|default> -- <target...>"
      return 64
  if targets.isEmpty then
    IO.eprintln "no targets provided"
    return 64

  let userOpts : Options ←
    if maxHbStr == "default" then
      pure Options.empty
    else
      match maxHbStr.toNat? with
      | some hb => pure (Options.empty.set `maxHeartbeats hb)
      | none =>
        IO.eprintln s!"invalid maxHeartbeats argument: {maxHbStr}"
        return 64

  let rawBytes ← IO.FS.readBinFile srcPath
  if rawBytes.data.any (· == 0x0d) then
    IO.eprintln "source contains carriage return (0x0D)"
    return 65
  let some source := String.fromUTF8? rawBytes
    | do
      IO.eprintln "source is not valid UTF-8"
      return 65

  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot
  unsafe Lean.enableInitializersExecution

  let inputCtx := Parser.mkInputContext source srcPath
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← Elab.processHeader header userOpts messages inputCtx
  let env := env.setMainModule (modNameStr.toName)
  if messages.hasErrors then
    for msg in messages.toList do
      IO.eprintln (← msg.toString)
    return 2

  let mut allMessages := messages
  let mut pState := parserState
  let mut cmdState := Command.mkState env MessageLog.empty userOpts
  let mut extracted : Array (String × Nat × Nat) := #[]

  repeat do
    let scope := cmdState.scopes.head!
    let pmctx : Parser.ParserModuleContext := {
      env := cmdState.env
      options := scope.opts
      currNamespace := scope.currNamespace
      openDecls := scope.openDecls
    }
    let cmdPos := pState.pos
    let (cmd, nextPState, parseMessages) :=
      Parser.parseCommand inputCtx pmctx pState MessageLog.empty
    pState := nextPState
    let parseHasErr := parseMessages.hasErrors
    allMessages := allMessages ++ parseMessages
    if Parser.isTerminalCommand cmd then
      break

    let currNs := cmdState.scopes.head!.currNamespace
    let cmdStateIn := { cmdState with messages := MessageLog.empty }
    match (← EIO.toIO' <| ((elabCommandTopLevel cmd).run {
      cmdPos := cmdPos
      fileName := srcPath
      fileMap := inputCtx.fileMap
      snap? := none
      cancelTk? := none
    }).run cmdStateIn) with
    | Except.error e =>
      IO.eprintln (← e.toMessageData.toString)
      return 2
    | Except.ok (_, nextCmdState) =>
      let elabHasErr := nextCmdState.messages.hasErrors
      allMessages := allMessages ++ nextCmdState.messages
      cmdState := { nextCmdState with messages := MessageLog.empty }
      if !parseHasErr && !elabHasErr then
        for declNode in collectDeclNodes cmd do
          if declNode.getNumArgs >= 2 then
            let mods := declNode[0]
            let inner := declNode[1]
            if inner.getKind == ``Lean.Parser.Command.theorem && inner.getNumArgs >= 4 then
              let declId := inner[1]
              let declVal := inner[3]
              let rawId := declId[0].getId
              let isPriv := hasPrivateModifier mods
              let fullName := resolveDeclName cmdState.env currNs rawId isPriv
              let fullStr := fullName.toString
              if targets.contains fullStr then
                match cmdState.env.find? fullName with
                | some (ConstantInfo.thmInfo _) =>
                  match declVal.getPos? (canonicalOnly := true), declVal.getTailPos? (canonicalOnly := true) with
                  | some sPos, some ePos =>
                    extracted := extracted.push (fullStr, sPos.byteIdx, ePos.byteIdx)
                  | _, _ =>
                    IO.eprintln s!"theorem {fullStr} has no canonical proof-body span"
                    return 3
                | _ =>
                  IO.eprintln s!"resolved theorem {fullStr} missing as thmInfo in environment"
                  return 3

  if allMessages.hasErrors then
    for msg in allMessages.toList do
      IO.eprintln (← msg.toString)
    return 2

  let sorted := extracted.qsort fun a b => a.2.1 < b.2.1
  IO.FS.writeFile outPath (formatSpanJson sorted)
  return 0
