import SigmaHarborSpace
import SigmaHarborOutput

/-! A polynomially bounded initial value generates a common transition field recoverable over arbitrary short labels. -/

namespace SigmaHarbor
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Uniform Row NewAxis)
open SigmaSequence (Fuel desk stage)
variable {I : Type} [LinearOrder I] [WellFoundedLT I]
variable {f : I → U u} {p : I → ℝ}
variable {C B : ℝ} {S : Set (U u)}
open SigmaLookup (Short lookup)
open SigmaTri (cl)
variable {L : ℕ → ℕ} {T : Set (U u)} {m : ℕ} {d : I → U u} {h : I → ℝ}

def Restorable (l : Tendsto M u atTop) (z : U u) (E : IntermediateField ℚ (U u)) :=
  ∀ m : ℕ,∃ (T : Set (U u)) (L : ℕ → ℕ),T.Finite ∧ T⊆(E : Set (U u)) ∧
    Short (m+1) u M L ∧ E≤ cl (insert z ((lookup l L : Set (U u)) ∪ T))

theorem seed (l : Tendsto M u atTop) {X : ℕ → ℕ} (b : ∀ᶠ j in u,0< X j ∧ X j≤ M j^n) :
    ∃ E : IntermediateField ℚ (U u),N u X∈E ∧ (Base l : Set (U u))⊆E ∧
      (∀ a∈E,a∈small (rate_top l)) ∧ Closed l E ∧ Restorable l (N u X) E := by
  let S := insert (N u X) (Base l : Set (U u))
  obtain ⟨T,_,d,g,h⟩ := space l (SigmaSequence.seed l b) (Set.subset_insert _ _)
  let E := cl (S ∪ T)
  have r : S⊆(E : Set (U u)) := fun _ e => le_acl _ (subset_adjoin ℚ _ (.inl e))
  refine ⟨E,r (Set.mem_insert ..),fun _ a => r (.inr a),d,g,?_⟩
  intro m
  obtain ⟨W,L,t,k,p,q⟩ := h m
  have a : (Base l:Set (U u)) ⊆ (lookup l L:Set (U u)) :=
    fun x e => (lookup l L).algebraMap_mem (⟨x,e⟩ : Base l)
  change E≤cl (insert (N u X) (Base l : Set (U u)) ∪ W ∪ (lookup l L : Set (U u))) at q
  rw [Set.insert_union,Set.insert_union,Set.union_right_comm,Set.union_eq_self_of_subset_left a] at q
  exact ⟨W,L,t,k,p,q⟩

#print axioms Restorable
#print axioms seed
end
end SigmaHarbor
