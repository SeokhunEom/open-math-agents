import SigmaBandHeight

/-! A matched nonconstant scale transports algebraic dependence across the graph. -/

namespace SigmaExtended
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : SigmaCorrespondence.Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {a q r b c t w u v a' q' r' b' c' t' w' : L}
open SigmaCorrespondence
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {s s' : L}

lemma transfer_field [CharZero L] (f : G.Fixes F) (e : G x (t*x')) (g : t∈F)
    (k : G y y') (h : IsAlgebraic (adjoin F {x}) y) :
    IsAlgebraic (adjoin F {x'}) y' := by
  apply isAlgebraic_iff_deriv_zero.mpr
  intro v
  let d := v.restrictScalars F
  have a : d (t*x')=0 := v.map_algebraMap
    ⟨_,mul_mem ((adjoin F {x'}).algebraMap_mem ⟨t,g⟩) (mem_adjoin_simple_self F x')⟩
  have w : Compatible G (0 : Derivation F L L) d {x} := by
    intro z b
    rw [Set.mem_singleton_iff.mp b]
    exact ⟨_,e,by rw [a,Derivation.zero_apply];exact G.zero⟩
  exact (G.same (implicit_value (generated f w) k h)).mp rfl

#print axioms transfer_field
end
end SigmaExtended
