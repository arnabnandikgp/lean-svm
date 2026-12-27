import LeanSVM.Runtime
import LeanSVM.LogData

/-! Small compiler fixtures. Their input pointer denotes prearranged test
bytes. These are not application handlers. -/
namespace Examples.CertificateCases
open LeanSVM

def compare (input : Ptr) : SolanaM Unit := do
  let result ← stackAlloc 8
  sysMemcmp input (input + 8) 8 result
  SolanaM.require ((← loadU32 result 0) == 0) 1

def returned (input : Ptr) : SolanaM Unit := do
  let out ← stackAlloc 8
  storeU64 out 0 (← loadU64 input 0)
  sysSetReturnData out 8

@[noinline] def writeWord (input out : Ptr) : SolanaM Unit := do
  storeU64 out 0 (← loadU64 input 0)

def helper (input : Ptr) : SolanaM Unit := do
  let out ← stackAlloc 8
  writeWord input out
  SolanaM.require ((← loadU64 out 0) == (← loadU64 input 0)) 1

def helperReturn (input : Ptr) : SolanaM Unit := do
  let out ← stackAlloc 8
  writeWord input out
  sysSetReturnData out 8

def binaryEvent (input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 16
  storeU64 buf 0 input
  storeU64 buf 8 3
  sysLogData buf 1

/-- Copy a fixed payload before writing its single binary-log descriptor. -/
def copyEvent (input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 48
  let payload := buf + 16
  memcpy payload input 32
  storeU64 buf 0 payload
  storeU64 buf 8 32
  sysLogData buf 1

def readReply (_input : Ptr) : SolanaM Unit := do
  let out ← stackAlloc 40
  let n ← sysGetReturnData out 8 (out + 8)
  SolanaM.require (n == 8) 1

end Examples.CertificateCases
