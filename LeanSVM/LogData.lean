import LeanSVM.Runtime

/-! Binary log fields in the modeled host. This definition assumes mapped,
readable slices. For allocated programs the compiler checks descriptor and
payload visibility separately. `CertifiedOutputs` includes the ordered log
on success under the runtime contract. -/
set_option autoImplicit false

namespace LeanSVM.LogData

private def digit (n : Nat) : Char :=
  if n < 26 then Char.ofNat (65 + n)
  else if n < 52 then Char.ofNat (97 + n - 26)
  else if n < 62 then Char.ofNat (48 + n - 52)
  else if n == 62 then '+' else '/'

private def chars : List UInt8 → List Char
  | [] => []
  | [a] => [digit (a.toNat / 4), digit (a.toNat % 4 * 16), '=', '=']
  | [a, b] => [digit (a.toNat / 4), digit (a.toNat % 4 * 16 + b.toNat / 16),
      digit (b.toNat % 16 * 4), '=']
  | a :: b :: c :: rest =>
    digit (a.toNat / 4) :: digit (a.toNat % 4 * 16 + b.toNat / 16) ::
    digit (b.toNat % 16 * 4 + c.toNat / 64) :: digit (c.toNat % 64) :: chars rest

def encode (bs : List UInt8) : String := String.ofList (chars bs)

def fields (s : SvmState) (p : Ptr) : Nat → List String
  | 0 => []
  | k + 1 =>
    let data := s.readU64 p
    let n := s.readU64 (p + 8)
    encode (s.readBytes data n.toNat) :: fields s (p + 16) k

end LeanSVM.LogData

namespace LeanSVM

/-- One `(address, length)` pair per field. The model records the host
prefix to distinguish binary logs from ordinary program messages. -/
@[noinline] def sysLogData (descriptors count : Ptr) (s : SvmState) : SvmStep Unit :=
  .ok () { s with logs := s.logs ++ ["Program data: " ++
    String.intercalate " " (LogData.fields s descriptors count.toNat)] }

end LeanSVM
