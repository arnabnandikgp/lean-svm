import LeanSVM.CPI
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.DslPdaSeedTable
import LeanSVM.Verify.Hygiene

/-! Exact descriptor layout and decoder for the generic four-slice signer writer.
The referenced bytes are read at invocation time. The caller must keep them
live and establish the relationship between those bytes and its application. -/
set_option autoImplicit false

namespace LeanSVM.Verify.FourSeedTable
open LeanSVM CPI DslPdaExt

def words (p a n b m c l d k : Ptr) : List Ptr := [a, n, b, m, c, l, d, k, p, 4]

def staged (s : SvmState) (p a n b m c l d k : Ptr) : SvmState :=
  writeU64Table p 0 (words p a n b m c l d k) s

theorem run (s : SvmState) (p a n b m c l d k : Ptr) :
    writePdaSignerSeeds4 p a n b m c l d k s =
      .ok (p + 64) (staged s p a n b m c l d k) := by
  unfold writePdaSignerSeeds4
  simp only [storeU64, Bind.bind, SolanaM.bind, rawStoreU64, Pure.pure, SolanaM.pure,
    staged, words, writeU64Table, UInt64.add_assoc]
  rfl

theorem outside (s : SvmState) (p a n b m c l d k x : Ptr) (fit : p.toNat + 80 ≤ 2 ^ 64)
    (off : x.toNat < p.toNat ∨ p.toNat + 80 ≤ x.toNat) :
    (staged s p a n b m c l d k).mem x = s.mem x :=
  writeU64Table_out p 0 _ s x fit off

theorem read (s : SvmState) (p a n b m c l d k : Ptr) (fit : p.toNat + 80 ≤ 2 ^ 64) :
    let u := staged s p a n b m c l d k
    u.readU64 (p + 64) = p ∧ u.readU64 (p + 72) = 4 ∧
    u.readU64 (p + 0) = a ∧ u.readU64 (p + 8) = n ∧
    u.readU64 (p + 16) = b ∧ u.readU64 (p + 24) = m ∧
    u.readU64 (p + 32) = c ∧ u.readU64 (p + 40) = l ∧
    u.readU64 (p + 48) = d ∧ u.readU64 (p + 56) = k := by
  have get := writeU64Table_get p 0 (words p a n b m c l d k) s
  exact ⟨get 8 (by change _ < 10; decide) fit, get 9 (by change _ < 10; decide) fit,
    get 0 (by change _ < 10; decide) fit, get 1 (by change _ < 10; decide) fit,
    get 2 (by change _ < 10; decide) fit, get 3 (by change _ < 10; decide) fit,
    get 4 (by change _ < 10; decide) fit, get 5 (by change _ < 10; decide) fit,
    get 6 (by change _ < 10; decide) fit, get 7 (by change _ < 10; decide) fit⟩

open CpiInvokeAuto

def valid (p n : Ptr) : Prop := n ≤ MAX_PDA_SEED_LEN ∧ (n ≠ 0 → p ≠ 0)

def payload (s : SvmState) (a n b m c l d k : Ptr) : List UInt8 :=
  memReadBytes s.mem a n.toNat ++ (memReadBytes s.mem b m.toNat ++
    (memReadBytes s.mem c l.toNat ++ (memReadBytes s.mem d k.toNat ++ [])))

/-- A later invocation may use a different memory, provided that all ten
words of the descriptor are still present. The four slices need not be
contiguous. -/
theorem decode (s u : SvmState) (p a n b m c l d k : Ptr) (fit : p.toNat + 80 ≤ 2 ^ 64)
    (ha : valid a n) (hb : valid b m) (hc : valid c l) (hd : valid d k)
    (keep : ∀ i : Nat, i < 10 →
      u.readU64 (p + UInt64.ofNat (8 * i)) = (staged s p a n b m c l d k).readU64 (p + UInt64.ofNat (8 * i))) :
    u.readU64 (p + 64) = p ∧ u.readU64 (p + 64 + 8) = 4 ∧
    decodeSignerSeedGroup u.mem p 4 = some (payload u a n b m c l d k) := by
  obtain ⟨group, count, ap, an, bp, bn, cp, cn, dp, dn⟩ := read s p a n b m c l d k fit
  refine ⟨(keep 8 (by decide)).trans group, ?_, ?_⟩
  · rw [UInt64.add_assoc]
    exact (keep 9 (by decide)).trans count
  change SeedGroupReady u p 4 _
  refine SeedGroupReady.cons (part := ⟨a, n⟩) ?_ ((keep 1 (by decide)).trans an) ha.1 ha.2 ?_
  · simpa using (keep 0 (by decide)).trans ap
  refine SeedGroupReady.cons (part := ⟨b, m⟩) ((keep 2 (by decide)).trans bp) ?_ hb.1 hb.2 ?_
  · rw [UInt64.add_assoc]
    exact (keep 3 (by decide)).trans bn
  refine SeedGroupReady.cons (part := ⟨c, l⟩) ?_ ?_ hc.1 hc.2 ?_
  · rw [UInt64.add_assoc]
    exact (keep 4 (by decide)).trans cp
  · simp only [UInt64.add_assoc]
    exact (keep 5 (by decide)).trans cn
  refine SeedGroupReady.cons (part := ⟨d, k⟩) ?_ ?_ hd.1 hd.2 (SeedGroupReady.nil _ _)
  · simp only [UInt64.add_assoc]
    exact (keep 6 (by decide)).trans dp
  · simp only [UInt64.add_assoc]
    exact (keep 7 (by decide)).trans dn

/-- Use the runtime's existing signer check after staging and any intervening
writes preserving the descriptor. The application supplies the program and
authority identities and establishes the contents of the referenced slices. -/
theorem signed {s u : SvmState} {p a n b m c l d k key : Ptr} {program bytes : List UInt8}
    (fit : p.toNat + 80 ≤ 2 ^ 64) (nz : p ≠ 0) (group : p + 64 ≠ 0)
    (ha : valid a n) (hb : valid b m) (hc : valid c l) (hd : valid d k)
    (keep : ∀ i : Nat, i < 10 →
      u.readU64 (p + UInt64.ofNat (8 * i)) = (staged s p a n b m c l d k).readU64 (p + UInt64.ofNat (8 * i)))
    (content : payload u a n b m c l d k = bytes)
    (size : program.length = 32)
    (authority : pdaDerive bytes program = memReadBytes u.mem key 32)
    (validAddress : Ed25519.isOffCurveBytes (pdaDerive bytes program) = true) :
    cpiSignedBySeeds u.mem program key (p + 64) 1 = true := by
  obtain ⟨ptr, count, decoded⟩ := decode s u p a n b m c l d k fit ha hb hc hd keep
  rw [content] at decoded
  exact cpiSignedBySeeds_of_decoded (seedsArr := p) (numSeeds := 4) group (by decide)
    (fun _ => nz) size ptr count decoded authority validAddress

end LeanSVM.Verify.FourSeedTable

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.FourSeedTable."
