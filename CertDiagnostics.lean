import LeanSVM.Compiler.CertDump
import LeanSVM.Compiler.ReturnDataDischarge
import LeanSVM.Compiler.CertifyDriver

/-!
Read-only diagnostics for compilation and kernel-certificate generation.
Use the production checkers. Never emit Lean proof terms, change an IR
program, or treat a successful probe as a certificate.
-/
set_option autoImplicit false

open Lean LeanSVM LeanSVM.Compiler LeanSVM.SBPF
open LowerCertificate LowerSource LowerABIEndToEnd LowerStackCell
open ProgramRefinement SpillReachability

namespace CertDiagnostics

private def report (stage : String) (ok : Bool) : IO Unit :=
  IO.println ((if ok then "ok " else "rejected ") ++ stage)

private def location (n : LowerNode) : String :=
  let loc := n.irLoc
  s!"node={n.id} fn={loc.helperLabel?.getD "entry"} block={loc.blockId} stmt={loc.stmtIdx}"

private def showNode (ctx : LowerCtx) (n : LowerNode) : IO Unit := do
  IO.println s!"rejected lowering {location n} rule={repr n.rule}"
  match n.srcCode with
  | .letBind _ (.externCall sym _) _ =>
    IO.println s!"  syscall={sym} shape={OrdinaryLift.Effects.checkSyscall ctx n} abi={checkSafeSyscallABI ctx n}"
  | _ => pure ()

/-- Report log-table and buffer checks separately even if another obligation
already rejects the program. These are diagnostics, never proof inputs. -/
private def memoryChecks (where_ : String) (layout : RuntimeFrameSafety.FrameLayoutCert) (ec : FuncCert)
    (hs : List FuncCert) (sp : Int) (sc : SpillProgCert) (p : Program) : IO Unit := do
  let floor := AllocBound.frameTop layout.maxDepth
  let tables := spillSites layout ec hs sp sc p PdaWitness.isLog
  report (where_ ++ ".logFields") (PdaWitness.checkLogArgs tables p sc floor)
  let sites := spillSites layout ec hs sp sc p ReplySites.want
  report (where_ ++ ".buffers") (sites.all (ReplySites.check floor))
  for site in sites do
    unless ReplySites.check floor site do
      let (_, sym, args) := site.1
      let facts := args.map site.2.get
      IO.println s!"rejected {where_}.buffer {sym} args={repr args} facts={repr facts}"

/-- Split the conjunction in validateCellWith only for reporting. -/
private def explainLower (ctx : LowerCtx) : IO Unit := do
  let p := ctx.target
  let rf := LowerRegFacts.computeRegFacts p
  let nf := LowerNarrowMask.computeNarrowFacts p
  report "lower.regFacts" (LowerRegFacts.checkRegFacts p rf)
  report "lower.narrowFacts" (LowerNarrowMask.checkNarrowFacts p nf)
  report "lower.source" (checkMonoProgram ctx.source)
  report "lower.cfg" (checkProgramCFG p)
  report "lower.ir" (OptimizeProofs.certifyLoweredProg p)
  report "lower.rodata" (checkRodataCert p p.rodataTables)
  report "lower.root" (checkRootBindingABI ctx.source ctx.rodata p ctx.cert)
  report "lower.links" (LowerHelperABI.checkNodeLinksABI ctx)
  report "lower.functions" (checkFunctionKinds p)
  for n in ctx.cert.nodes do
    unless checkCellNode rf nf ctx n do showNode ctx n

private def externs (ctx : LowerCtx) : IO Unit := do
  report "kernel.extern" (ReturnDataDischarge.checkExternSupported ctx)
  for n in ctx.cert.nodes do
    if let .letBind _ (.externCall sym _) _ := n.srcCode then
      -- The upstream checker is a conjunction over nodes. Check each
      -- singleton using the same predicate, without copying its allowlist.
      let one := { ctx with cert := { ctx.cert with nodes := #[n] } }
      unless ReturnDataDischarge.checkExternSupported one do
        IO.println s!"unsupported {sym} {location n}"

private def cells (raw : Program) : IO Bool := do
  unless raw.allocates do return true
  let (p, facts) := CellNormal.normalize raw
  let normalized := CellNormal.checkNormal facts raw p && p.allocates
  report "cell.normalize" normalized
  unless normalized do return false
  let layout := ReplayLayout.inferFrame p
  let sp : Int := ExecutionContract.sbpfInitStackSp.toNat
  let ec := CellCheck.noSpill p.entry
  let hs := p.helpers.toList.map CellCheck.noSpill
  let sc := SpillCertSynth.synthSpillProgCert p sp layout.maxDepth true
  let common := [("cell.layout", RuntimeFrameSafety.checkFrameLayout layout p),
    ("cell.frames", RuntimeFrameSafety.checkCertFrames layout ec hs),
    ("cell.arity", CellCheck.checkArity p),
    ("cell.allocation", HostSafeCert.checkCertAllocMatch p ec hs)]
  for (stage, ok) in common do report stage ok
  let spill := checkSpillProgFrame layout ec hs sp sc p
  report "cell.spill" spill
  unless spill do
    report "cell.spill.head" (spillProgHead layout sp sc p)
    for u in [:p.helpers.size + 1] do
      unless spillNodeCheck layout ec hs sp sc p u do
        let some (d, fc, f) := spillNodeInfo layout ec hs sp sc p u
          | throw (IO.userError s!"no spill certificate at function {u}")
        IO.println s!"rejected spill function={u} label={f.labelPrefix}"
        report "cell.spill.functionHead" (spillNodeHead sc p u d fc f)
        for b in f.blocks do
          unless spillNodeBlock sc p u d fc f b do
            IO.println s!"rejected spill function={u} block={b.id}"
            if let some e := lookupKey fc.blocks b.id then
              let mut state : SpillState := (e, blockWritten fc b.id, !sc.useAccWalk || b.id ∈ d.clean)
              let mut rejected := false
              for i in [:b.stmts.size] do
                let stmt := b.stmts[i]!
                let some next := spillNodeRun sc p u d f state [stmt] | do
                  IO.println s!"rejected spill step={i} instruction={repr stmt}"
                  IO.println s!"  block entry {repr e.entries}"
                  rejected := true
                  break
                state := next
              if !rejected then
                IO.println s!"rejected spill exit {repr b.term}"
            for s in b.stmts do
              if let .syscall _ sym _ := s then
                IO.println s!"  block contains syscall={sym}"
  -- This is an independent probe. It can expose a later blocker even
  -- when the certificate writer stops at the preceding frame checks.
  report "cell.hostCalls" (HostSafeCert.checkAllocSyscalls p)
  let host := HostSafeCert.checkHostSafeAlloc layout ec hs sp sc p
  report "cell.host" host
  unless host do memoryChecks "cell" layout ec hs sp sc p
  return common.all Prod.snd && spill && host

private def emitted (r : CertifiedCompileResult) : IO Bool := do
  unless r.rawProg.allocates do return true
  let layout := ReplayLayout.inferFrame r.rawProg
  let sp : Int := ExecutionContract.sbpfInitStackSp.toNat
  let p := r.optProg
  let accepts := fun c => checkSpillProgFrame layout r.entryCert r.helperCerts sp c p
  let sc := SpillCertPrune.pruneSpillCert p accepts
    (SpillCertSynth.synthSpillProgCert p sp layout.maxDepth true)
  let spill := accepts sc
  let host := HostSafeCert.checkHostSafeAlloc layout r.entryCert r.helperCerts sp sc p
  report "emitted.spill" spill
  report "emitted.host" host
  unless host do memoryChecks "emitted" layout r.entryCert r.helperCerts sp sc p
  return spill && host

/-- A refusal has a different status from a broken invocation. -/
def run (env : Environment) (entry : Name) (expected : Option String) : IO UInt32 := do
  let r ← IO.ofExcept (compileEntrypointCertified env entry)
  let digest := CertificateSHA256.toHex (CertificateSHA256.sha256 r.elfBytes)
  IO.println s!"{entry} bytes={r.elfBytes.size} sha256={digest}"
  if let some path := expected then
    unless (← IO.FS.readBinFile path).data == r.elfBytes.data do
      throw (IO.userError "supplied ELF differs from compiled bytes")
    IO.println "ok supplied ELF"
  match certifyModeStages .strict env entry {} r with
  | .error why =>
    IO.println s!"rejected strict: {why}"
    let (m, ro) ← IO.ofExcept (LowerExtract.extractForLower env entry)
    let ev ← IO.ofExcept (LowerTrace.emitRaw entry r.rawProg m ro)
    let ctx : LowerCtx := ⟨m, ro, r.rawProg, ev.lowerCert⟩
    explainLower ctx
    externs ctx
    return 2
  | .ok checked =>
    report "strict" true
    let some ev := checked.lowerEvidence? | throw (IO.userError "missing lowering evidence")
    let ctx : LowerCtx := ⟨ev.monoProg, ev.rodata, checked.rawProg, ev.lowerCert⟩
    externs ctx
    let ok ← cells checked.rawProg
    let opt ← emitted checked
    let ok := ok && opt && ReturnDataDischarge.checkExternSupported ctx
    IO.println "Diagnostics only. Run certify --kernel-proof separately."
    return if ok then 0 else 2

end CertDiagnostics

def main (args : List String) : IO UInt32 := do
  let mod :: entry :: rest := args | throw (IO.userError "expected MODULE ENTRY [ELF]")
  unless rest.length ≤ 1 do throw (IO.userError "expected MODULE ENTRY [ELF]")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod.toName}] {}
  CertDiagnostics.run env entry.toName rest.head?
