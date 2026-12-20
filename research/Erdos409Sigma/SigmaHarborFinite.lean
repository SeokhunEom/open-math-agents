import SigmaHarborBasis

/-! Compress any collection observed in the common field using finitely many of its own coordinates. -/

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

lemma Restorable.finite {W : Set (U u)} (h : Restorable l z E) (v : W⊆(E : Set (U u)))
    (m : ℕ) : ∃ (T : Set (U u)) (L : ℕ → ℕ),T.Finite ∧ T⊆W ∧ Short (m+1) u M L ∧
      W⊆(cl (insert z ((lookup l L : Set (U u)) ∪ T)) : Set (U u)) := by
  obtain ⟨R,L,t,_,b,k⟩ := h m
  rw [←Set.insert_union] at k
  obtain ⟨T,d,g,e⟩ := prune (W:=W) (S:=insert z (lookup l L : Set (U u))) t
    (fun _ a => k (v a))
  rw [Set.insert_union] at e
  exact ⟨T,L,d,g,b,e⟩

#print axioms Restorable.finite
end
end SigmaHarbor
