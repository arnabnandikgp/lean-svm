import LeanSVM.LogData

namespace Tests.LogData
open LeanSVM

example : LogData.encode [] = "" := by decide +kernel
example : LogData.encode [0] = "AA==" := by decide +kernel
example : LogData.encode [255, 254] = "//4=" := by decide +kernel
example : LogData.encode [251, 255, 255, 0] = "+///AA==" := by decide +kernel

private def bank : SvmState :=
  let s := (SvmState.empty.writeU64 16 80).writeU64 24 1
  let s := (s.writeU64 32 88).writeU64 40 2
  { ((s.writeU8 80 65).writeU8 88 66).writeU8 89 67 with logs := ["before"] }

private def logged : List String :=
  match sysLogData 16 2 bank with
  | .ok _ t => t.logs
  | .err _ _ => []

example : logged = ["before", "Program data: QQ== QkM="] := by decide +kernel

theorem no_memory_write (s : SvmState) (p n : Ptr) :
    ∀ t, sysLogData p n s = .ok () t → t.mem = s.mem ∧ t.returnData = s.returnData := by
  intro t h
  unfold sysLogData at h
  cases h
  exact ⟨rfl, rfl⟩

end Tests.LogData
