import LeanSVM.Compiler.OptimizeEndToEnd
import LeanSVM.Compiler.CertChunk

/-! Split the forward optimizer step into a header and independent runs of
block pairs. Each generated result goes back through the original predicate. -/
set_option autoImplicit false
namespace LeanSVM.Compiler.ForwardPieces
open OptimizeProofs

abbrev Step := OptStep × OptStepCert

def rows (s : Step) : List (Block × Block) :=
  List.zip s.1.before.blocks.toList s.1.after.blocks.toList

def header (s : Step) : Bool :=
  match s.1.kind, s.2 with
  | .forwardOpt, .forwardOpt factMap ids =>
    let f := s.1.before
    let f' := s.1.after
    let reach := (natMask ids).testBit
    (f.params == f'.params) &&
    checkBlocksCFG f.params f.blocks.toList &&
    checkBlocksCFG f'.params f'.blocks.toList &&
    (f.blocks.size == f'.blocks.size) &&
    reach 0 &&
    (lookupSymFacts factMap 0).isEmpty
  | _, _ => false

def row (s : Step) : (Block × Block) → Bool :=
  match s.2 with
  | .forwardOpt factMap ids =>
    let f := s.1.before
    let reach := (natMask ids).testBit
    fun (b, b') =>
      (b.id == b'.id) &&
      (b.params == b'.params) &&
      if !reach b.id then true
      else
        match checkForwardStmts (lookupSymFacts factMap b.id) [] b.stmts.toList b'.stmts.toList with
        | none => false
        | some endFacts =>
          checkForwardTerm endFacts b.term b'.term &&
          b'.term.edges.all fun (tgt, args) =>
            reach tgt &&
            match findBlock? f.blocks.toList tgt with
            | some tb =>
              listNoDup tb.params.toList &&
              (tb.params.size == args.size) &&
              (lookupSymFacts factMap tgt).all (checkSymFactEdgeOne endFacts tb.params.toList args.toList)
            | none => false
  | _ => fun _ => false

theorem checked (s : Step) (ok : header s = true) (all : (rows s).all (row s) = true) :
    validateOptStepWithCert s.1 s.2 = true := by
  rcases s with ⟨⟨k, f, g⟩, cert⟩
  cases k <;> cases cert <;> try contradiction
  exact Bool.and_eq_true_iff.mpr ⟨ok, all⟩

end LeanSVM.Compiler.ForwardPieces
