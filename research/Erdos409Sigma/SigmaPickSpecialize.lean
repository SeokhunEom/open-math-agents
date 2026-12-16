import SigmaPickDiagonal

/-! Specialize earlier coordinates while keeping control of the polynomial degree on a fresh row. -/

namespace SigmaPick
noncomputable section
open Finset Filter MvPolynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {T : ℕ → Type} {H A : Type}
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog SigmaVojta
open SigmaPaint (Sparse point)

def specialize (x : A → ℚ) (p : MvPolynomial (H ⊕ A) ℚ) :=
  MvPolynomial.map (aeval x).toRingHom (sumAlgEquiv ℚ H A p)

lemma specialize_eval (x : A → ℚ) (y : H → ℚ) (p : MvPolynomial (H ⊕ A) ℚ) :
    aeval (Sum.elim y x) p = aeval y (specialize x p) := by
  have e : aeval (Sum.elim y x) =
      (aeval y).comp ((MvPolynomial.mapAlgHom (aeval x)).comp
        (sumAlgEquiv ℚ H A).toAlgHom) := by
    ext (i|j) <;> simp
  exact DFunLike.congr_fun e p

lemma specialize_box (x : A → ℚ) (p : MvPolynomial (H ⊕ A) ℚ) {n : ℕ}
    (h : (sumAlgEquiv ℚ H A p).totalDegree ≤ n) :
    specialize x p ∈ restrictDegree H ℚ n := by
  apply (mem_restrictDegree _ _ _).mpr
  intro s hs j
  have u := support_map_subset (aeval x).toRingHom (sumAlgEquiv ℚ H A p) hs
  exact (degreeOf_le_iff.mp (degreeOf_le_totalDegree _ j) s u).trans h

lemma lift_eval (u : Ultrafilter ℕ) (x : ℕ → A → ℕ) (p : MvPolynomial A ℚ) :
    aeval (Z u x) p = liftQ u (fun n => aeval (point (x n)) p) := by
  let f : A → ℕ → ℚ := fun j n => (x n j:ℚ)
  have w : aeval f p = fun n => aeval (point (x n)) p := by
    funext n
    let g := Pi.evalRingHom (fun _ : ℕ => ℚ) n
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval f g.toRatAlgHom) p
  rw [←w]
  exact (DFunLike.congr_fun (MvPolynomial.comp_aeval f (liftQ u).toRatAlgHom) p).symm

#print axioms specialize_eval
#print axioms specialize_box
#print axioms lift_eval
end
end SigmaPick
