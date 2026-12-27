import LeanSVM.Compiler.CertKernel

namespace Tests.OutputStatement
open Lean LeanSVM.Compiler.CertKernel

def entry (_input : LeanSVM.Ptr) : LeanSVM.SolanaM Unit := pure ()

/-- A correct name with a different statement must fail the driver check. -/
theorem certifiedOutputs_so : True := trivial

run_cmd do
  match checkStatement (← getEnv) ``certifiedOutputs_so ByteArray.empty ``entry with
  | .ok _ => throwError "The driver accepted a different proposition"
  | .error msg =>
    unless msg.contains "declaration type mismatch" do
      throwError "Unexpected rejection {msg}"

end Tests.OutputStatement
