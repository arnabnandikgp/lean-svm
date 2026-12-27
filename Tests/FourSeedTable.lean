import LeanSVM.Verify.FourSeedTable

namespace Tests.FourSeedTable
open LeanSVM Verify.FourSeedTable

private def initial : SvmState :=
  (((SvmState.empty.writeU8 120 1).writeU8 130 2).writeU8 140 3).writeU8 150 4

private def decodeAfterWrite (first : Ptr) : Option (List UInt8) :=
  match CPI.writePdaSignerSeeds4 16 120 first 130 1 140 1 150 1 initial with
  | .ok group u => decodeSignerSeedGroup u.mem (u.readU64 group) (u.readU64 (group + 8)).toNat
  | .err _ _ => none

example : decodeAfterWrite 1 = some [1, 2, 3, 4] := by decide +kernel
example : decodeAfterWrite 33 = none := by decide +kernel

end Tests.FourSeedTable
