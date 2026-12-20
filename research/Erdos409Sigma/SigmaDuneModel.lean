import SigmaDuneShift

/-! The shared constants and the two partial derivatives realize the prescribed frame. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)
variable {J I A : Type} {a q r M n k K d w : ℕ} {v : Place ℚ}
variable {p b : Place ℚ → ℝ} {ε C B : ℝ}
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaRank (ld)
open SigmaIncline (Admits)
variable {f g : J → ℚ} {F : Type} [Field F]
open SigmaGenericPair (variableAt)
variable {T Q : ℕ → ℕ} {Y Z : J → U u}
open SigmaSum
open SigmaDouble (Columns prod_price shared_price expense area by_pairs vars along)
open SigmaVolumeModel SigmaRelativeBudget

open SigmaVolumeTest
variable {s : ℕ → A → ℕ} {H : ℕ → ℝ} {δ : ℝ}
open SigmaDouble (lift liftprod)
open SigmaDouble (along_a along_q)
variable [CharZero F] {s : A → F} {d : Columns A I → Derivation ℚ F F}
variable {a q w : I → F} {M : F} {f g : I → J → F}
open SigmaDouble (initial_a initial_q inside along_fixed Match)
open SigmaRelativeBudget
variable {B C : F} {E : Type} [Field E] [CharZero E]
variable {T : Set E} {P Q : Derivation ℚ E E} {X Y : J → E} {R : E} {φ : I → E →+* F}
open SigmaDouble (closureOf)

abbrev copies (φ : I → E →+* F) (X : J → E) := fun i j => φ i (X j)

theorem make_frame (c : Coordinates (vars s a q) d) (h : Shift s M B C a q w)
    (m : ∀ i,Match s (a i) (q i) (φ i) T P Q)
    (p : ∀ j,X j∈closureOf T) (n : ∀ j,X j≠0) (e : ∀ j,Q (X j)=Y j*X j/R)
    (r : ∀ i,q i=φ i R) :
    Frame s M a q w (copies φ X) (copies φ Y) d := by
  refine ⟨c,?_,?_,?_,?_⟩
  · intro i
    simp [h.affine c,along_a c,along_q c]
  · intro i j
    unfold copies
    rw [((m i).axes c (p j)).2,e,map_div₀,map_mul,r]
  · exact fun i j => (map_ne_zero_iff (φ i) (φ i).injective).mpr (n j)
  intro i j ij k t z
  have u₁ : along d i k (a j)=0 := by simp [along_a c,ij]
  have u₂ : along d i k (q j)=0 := by simp [along_q c,ij]
  have u₃ : along d i k (w j)=0 := by rw [h.affine c,u₁,u₂];ring
  revert z
  rw [Fin.forall_fin_two]
  cases t with
  | none => exact ⟨u₃,u₂⟩
  | some l => exact ⟨u₁,(m j).off c ij k (p l)⟩

#print axioms make_frame
end
end SigmaDune
