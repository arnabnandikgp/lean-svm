import LeanSVM.Verify.ReplyCheck

namespace Tests.ReplyCheck
open LeanSVM

-- Two consecutive replies use the same destinations. Check the length
-- before examining either output, even if the old bytes still match.
private def check (s : SvmState) (n : Ptr) : Bool :=
  match sysGetReturnData 100 n 128 s with
  | .err _ _ => false
  | .ok got t =>
    got == n && (match pubkeyEq 128 200 t with
    | .ok true _ =>
      match sysMemcmp 100 240 n 256 t with
      | .ok _ u => u.readU32 256 == 0
      | .err _ _ => false
    | _ => false)

private def after (bs : List UInt8) (producer : UInt8) : SvmState :=
  let before := (SvmState.empty.writeU8 200 9).writeBytes 240 [1, 2]
  let old := (before.writeU8 128 9).writeBytes 100 [1, 2]
  { old with returnData := bs, returnDataProgramId := producer :: List.replicate 31 0 }

example : check (after [1, 2] 9) 2 = true := by decide +kernel
example : check (after [1, 2] 8) 2 = false := by decide +kernel
example : check (after [1, 3] 9) 2 = false := by decide +kernel
example : check (after [1] 9) 2 = false := by decide +kernel
example : check (after [1, 2, 3] 9) 2 = false := by decide +kernel
example : check (after [] 9) 2 = false := by decide +kernel

end Tests.ReplyCheck
