import Lean
import Lean.Util.TestExtern

open Lean Elab Command

private def skippedQuotationKinds : Array Name := #[
  ``Lean.Parser.Term.quot,
  ``Lean.Parser.Term.precheckedQuot,
  ``Lean.Parser.Command.quot,
  ``Lean.Parser.Term.dynamicQuot,
  ``Lean.Parser.Tactic.quot,
  ``Lean.Parser.Tactic.quotSeq
]

private def disallowedEvalKinds : Array Name := #[
  ``Lean.Parser.Command.eval,
  ``Lean.Parser.Command.evalBang,
  ``Lean.Parser.Command.guardCmd,
  ``Lean.runCmd,
  ``Lean.runElab,
  ``Lean.runMeta,
  ``Lean.testExternCmd
]

private structure EvalHit where
  commandIndex : Nat
  kind : String
  wrapperKind : Option String
  lfStart : Nat
  lfEnd : Nat
  line : Nat
  column : Nat

private structure MsgItem where
  severity : String
  line : Nat
  column : Nat
  message : String

private partial def collectEvalHits
    (commandIndex : Nat)
    (fileMap : FileMap)
    (fallbackStartIdx : Nat)
    (fallbackEndIdx : Nat)
    (fallbackPos : Position)
    (wrapper? : Option String)
    (stx : Syntax) : Array EvalHit :=
  let kind := stx.getKind
  if skippedQuotationKinds.contains kind then
    #[]
  else if disallowedEvalKinds.contains kind then
    let (sIdx, pos) :=
      match stx.getPos? (canonicalOnly := false) with
      | some sPos => (sPos.byteIdx, fileMap.toPosition sPos)
      | none => (fallbackStartIdx, fallbackPos)
    let rawEnd :=
      match stx.getTailPos? (canonicalOnly := false) with
      | some ePos => ePos.byteIdx
      | none => fallbackEndIdx
    let eIdx := if rawEnd >= sIdx then rawEnd else sIdx
    #[{
      commandIndex := commandIndex
      kind := kind.toString
      wrapperKind := wrapper?
      lfStart := sIdx
      lfEnd := eIdx
      line := pos.line
      column := pos.column
    }]
  else
    let nextWrapper :=
      match wrapper? with
      | some w => some w
      | none =>
        if kind == Name.anonymous || kind == `null || kind == choiceKind then
          none
        else
          some kind.toString
    stx.getArgs.foldl
      (fun acc arg => acc ++ collectEvalHits commandIndex fileMap fallbackStartIdx fallbackEndIdx fallbackPos nextWrapper arg)
      #[]

private def dedupHits (hits : Array EvalHit) : Array EvalHit :=
  hits.foldl (init := #[]) fun acc h =>
    if acc.any (fun prev => prev.kind == h.kind && prev.lfStart == h.lfStart && prev.lfEnd == h.lfEnd) then
      acc
    else
      acc.push h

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

private def isNamedDeclKind (k : Name) : Bool :=
  k == ``Lean.Parser.Command.definition ||
  k == ``Lean.Parser.Command.theorem ||
  k == ``Lean.Parser.Command.abbrev ||
  k == ``Lean.Parser.Command.opaque ||
  k == ``Lean.Parser.Command.axiom ||
  k == ``Lean.Parser.Command.inductive ||
  k == ``Lean.Parser.Command.classInductive ||
  k == ``Lean.Parser.Command.structure

private def severityToString : MessageSeverity → String
  | .information => "info"
  | .warning => "warning"
  | .error => "error"

private def collectSnapshotMessages
    (tasks : Array (Language.SnapshotTask Language.SnapshotTree)) : MessageLog :=
  tasks.foldl (init := MessageLog.empty) fun acc t =>
    t.get.getAll.foldl (init := acc) fun acc2 snap =>
      acc2 ++ snap.diagnostics.msgLog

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

private def formatHitJson (h : EvalHit) : String :=
  let wrapperJson := match h.wrapperKind with
    | some w => jsonEscape w
    | none => "null"
  "{\"command_index\":" ++ toString h.commandIndex ++
    ",\"kind\":" ++ jsonEscape h.kind ++
    ",\"wrapper_kind\":" ++ wrapperJson ++
    ",\"lf_start\":" ++ toString h.lfStart ++
    ",\"lf_end\":" ++ toString h.lfEnd ++
    ",\"line\":" ++ toString h.line ++
    ",\"column\":" ++ toString h.column ++ "}"

private def formatMsgJson (m : MsgItem) : String :=
  "{\"severity\":" ++ jsonEscape m.severity ++
    ",\"line\":" ++ toString m.line ++
    ",\"column\":" ++ toString m.column ++
    ",\"message\":" ++ jsonEscape m.message ++ "}"

private def formatReportJson
    (headerFailed : Bool)
    (skippedCommands : Nat)
    (hits : Array EvalHit)
    (msgs : Array MsgItem)
    (decls : Array String) : String :=
  let hitsStr := String.intercalate "," (hits.toList.map formatHitJson)
  let msgsStr := String.intercalate "," (msgs.toList.map formatMsgJson)
  let declsStr := String.intercalate "," (decls.toList.map jsonEscape)
  let hfStr := if headerFailed then "true" else "false"
  "{\"schema\":\"krino.restricted-check/0\"" ++
    ",\"header_failed\":" ++ hfStr ++
    ",\"skipped_commands\":" ++ toString skippedCommands ++
    ",\"skipped\":[" ++ hitsStr ++ "]" ++
    ",\"messages\":[" ++ msgsStr ++ "]" ++
    ",\"declarations\":[" ++ declsStr ++ "]}\n"

private def collectMessages (log : MessageLog) (extra : Array MsgItem) : IO (Array MsgItem) := do
  let mut items : Array MsgItem := #[]
  for msg in log.toList do
    let text ← msg.data.toString
    items := items.push {
      severity := severityToString msg.severity
      line := msg.pos.line
      column := msg.pos.column
      message := text
    }
  return items ++ extra

private def writeReportNew (outPath : String) (json : String) : IO Unit := do
  let h ← IO.FS.Handle.mk (outPath : System.FilePath) .writeNew
  h.putStr json
  h.flush

private def moduleNameFromRelPath (rel : String) : Name :=
  (rel.splitOn "/").foldl (init := Name.anonymous) fun acc seg =>
    if seg.isEmpty then acc else Name.mkStr acc seg

def main (args : List String) : IO UInt32 := do
  let [modNameStr, srcPath, outPath, maxHbStr] := args
    | do
      IO.eprintln "usage: restricted_check.lean <module> <srcPath> <outPath> <maxHeartbeats|default>"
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
  let some source := String.fromUTF8? rawBytes
    | do
      IO.eprintln "source is not valid UTF-8"
      return 65

  let sysroot : System.FilePath ← match ← IO.getEnv "LEAN_SYSROOT" with
    | some root => pure (root : System.FilePath)
    | none => Lean.findSysroot
  Lean.initSearchPath sysroot
  unsafe Lean.enableInitializersExecution

  let inputCtx := Parser.mkInputContext source srcPath
  let (header, parserState, headerMessages) ← Parser.parseHeader inputCtx
  let (env, headerMessages) ←
    Elab.processHeader header userOpts headerMessages inputCtx (mainModule := moduleNameFromRelPath modNameStr)
  if headerMessages.hasErrors then
    let msgItems ← collectMessages headerMessages #[]
    writeReportNew outPath (formatReportJson true 0 #[] msgItems #[])
    return 0

  let mut allMessages := headerMessages
  let mut extraErrors : Array MsgItem := #[]
  let mut cmdIdx : Nat := 0
  let mut skippedCommands : Nat := 0
  let mut skippedHits : Array EvalHit := #[]
  let mut elaboratedDecls : Array String := #[]
  let mut pState := parserState
  let mut cmdState := Command.mkState env MessageLog.empty userOpts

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
    let isTerm := Parser.isTerminalCommand cmd

    let thisCmdIdx := cmdIdx
    cmdIdx := cmdIdx + 1

    let fbStartPos := (cmd.getPos? (canonicalOnly := false)).getD cmdPos
    let fbStartIdx := fbStartPos.byteIdx
    let fbEndIdx :=
      match cmd.getTailPos? (canonicalOnly := false) with
      | some p => p.byteIdx
      | none => fbStartIdx
    let fbPos := inputCtx.fileMap.toPosition fbStartPos
    let hits := dedupHits (collectEvalHits thisCmdIdx inputCtx.fileMap fbStartIdx fbEndIdx fbPos none cmd)
    if !hits.isEmpty then
      skippedCommands := skippedCommands + 1
      skippedHits := skippedHits ++ hits
    else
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
        let text ← e.toMessageData.toString
        let pos := inputCtx.fileMap.toPosition cmdPos
        extraErrors := extraErrors.push {
          severity := "error"
          line := pos.line
          column := pos.column
          message := text
        }
      | Except.ok (_, nextCmdState) =>
        let snapMsgs := collectSnapshotMessages nextCmdState.snapshotTasks
        let cmdMsgs := nextCmdState.messages ++ snapMsgs
        let elabHasErr := cmdMsgs.hasErrors
        allMessages := allMessages ++ cmdMsgs
        cmdState := { nextCmdState with messages := MessageLog.empty, snapshotTasks := #[] }
        if !parseHasErr && !elabHasErr then
          for declNode in collectDeclNodes cmd do
            if declNode.getNumArgs >= 2 then
              let mods := declNode[0]
              let inner := declNode[1]
              if isNamedDeclKind inner.getKind && inner.getNumArgs >= 2 then
                let declId := inner[1]
                if declId.getNumArgs >= 1 then
                  let rawId := declId[0].getId
                  if !rawId.isAnonymous then
                    let isPriv := hasPrivateModifier mods
                    let fullName := resolveDeclName cmdState.env currNs rawId isPriv
                    if (cmdState.env.find? fullName).isSome then
                      elaboratedDecls := elaboratedDecls.push fullName.toString

    if isTerm then
      break

  let msgItems ← collectMessages allMessages extraErrors
  writeReportNew outPath (formatReportJson false skippedCommands skippedHits msgItems elaboratedDecls)
  return 0
