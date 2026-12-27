import LeanSVM.CPI

/-! C09. Isolated four-seed signing fixture. The receiver is a fixed synthetic
token account. Transaction data selects an amount and a synthetic signer.
No user ledger or production vault is attached to this entry. -/
set_option autoImplicit false
namespace Examples.VaultTransfer
open LeanSVM

open LeanSVM.CPI in
@[inline] def issue (tokProg source mint dest authority : AccountView)
    (amount : UInt64) (decimals : UInt8) (group : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data  := buf + 328
  storeU8  data 0 12
  storeU64 data 1 amount
  storeU8  data 9 decimals
  writeMeta metas        source    1 0
  writeMeta (metas + 16) mint      0 0
  writeMeta (metas + 32) dest      1 0
  writeMeta (metas + 48) authority 0 1
  writeAccountInfo infos         source
  writeAccountInfo (infos + 56)  mint
  writeAccountInfo (infos + 112) dest
  writeAccountInfo (infos + 168) authority
  writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let count : UInt64 := if group == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 group count
  SolanaM.require (rc == 0) rc

/-- 32 bytes of account pointers, 16 of signer payload and 80 of descriptors.
The instruction supplies domain, shard and bump in the low five bytes of cfg. -/
@[inline] def stage (p src mint dst auth cfg : Ptr) : SolanaM Ptr := do
  storeU64 p 0 src
  storeU64 p 8 mint
  storeU64 p 16 dst
  storeU64 p 24 auth
  storeU64 p 32 0x75615f746c756176
  storeU64 p 40 ((0x6874 : UInt64) ||| (cfg <<< (16 : UInt64)))
  CPI.writePdaSignerSeeds4 (p + 48) (p + 32) 10 (p + 42) 2 (p + 44) 2 (p + 46) 1

@[inline] def send (token src mint dst auth : AccountView) (amount cfg : UInt64) : SolanaM Unit := do
  let p ← stackAlloc 128
  let group ← stage p src mint dst auth cfg
  issue token src mint dst auth amount 6 group

@[noinline] def target (dst auth : AccountView) : SolanaM Unit := do
  let signer ← rawLoadU8 (auth + ABI.accIsSignerOffset)
  let k := AccountView.keyPtr dst
  let x ← loadU64 k 0
  let y ← loadU64 k 8
  let z ← loadU64 k 16
  let w ← loadU64 k 24
  let word : UInt64 := 0x1010101010101010
  SolanaM.require (signer == 0 && x == word && y == word && z == word && w == word) Err.invalidAccountData

def entry (input : Ptr) : SolanaM Unit := do
  SolanaM.require ((← rawLoadU64 input) == 5) Err.invalidAccountData
  let (src, mint, dst, auth, token, ix, _) ← Input.parseStrict5 input
  SolanaM.require (ix.len == 16) Err.invalidInstructionData
  let amount ← rawLoadU64 ix.ptr
  let cfg ← loadU64 ix.ptr 8
  SolanaM.require (amount != 0 && cfg < 1099511627776) Err.invalidInstructionData
  target dst auth
  CPI.checkTokenProg token
  send token src mint dst auth amount cfg

end Examples.VaultTransfer
