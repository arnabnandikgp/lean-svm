import LeanSVM.Compiler.ForwardPieces

namespace Tests.ForwardPieces
open LeanSVM.Compiler LeanSVM.Compiler.ForwardPieces

private def fn (last : Term) : Func :=
  { name := "five", params := #[0],
    blocks := #[{ id := 0, term := .jmp 4 #[] }, { id := 1 }, { id := 2 },
      { id := 3 }, { id := 4, term := last }] }

private def testStep (last : Term) : Step :=
  (⟨.forwardOpt, fn (.ret 0), fn last⟩, .forwardOpt [] [0, 4])

private def ok := testStep (.ret 0)
private def changed := testStep .unreach

theorem valid : OptimizeProofs.validateOptStepWithCert ok.1 ok.2 = true :=
  checked ok (by decide +kernel)
    (CertChunk.all_drop_step 0 4 (by decide +kernel)
      (CertChunk.all_drop_step 4 4 (by decide +kernel) (by decide +kernel)))

-- The header and the first batch succeed even when the final return changes.
example : header changed = true := by decide +kernel
example : ((rows changed).take 4).all (row changed) = true := by decide +kernel
example : (((rows changed).drop 4).take 4).all (row changed) = false := by decide +kernel
example : OptimizeProofs.validateOptStepWithCert changed.1 changed.2 = false := by decide +kernel

end Tests.ForwardPieces
