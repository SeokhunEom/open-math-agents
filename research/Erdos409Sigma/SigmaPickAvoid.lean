import SigmaPickSpecialize

/-! Algebraic independence keeps a chosen coefficient nonzero after specialization. Sparsity supplies an avoiding point. -/

namespace SigmaPick
noncomputable section
open Finset Filter MvPolynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {T : ℕ → Type} {H A : Type}
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog SigmaVojta
open SigmaPaint (Sparse point)

lemma survives (x : ℕ → A → ℕ) (v : AlgebraicIndependent ℚ (Z u x))
    (p : MvPolynomial (H ⊕ A) ℚ) (e : p ≠ 0) :
    ∀ᶠ n in u, specialize (point (x n)) p ≠ 0 := by
  obtain ⟨m,t⟩ := exists_coeff_ne_zero
    (show sumAlgEquiv ℚ H A p ≠ 0 from fun h => e ((sumAlgEquiv ℚ H A).injective
      (h.trans (map_zero _).symm)))
  have w := mt (v.eq_zero_of_aeval_eq_zero _ ) t
  rw [lift_eval] at w
  filter_upwards [mk_ne_zero.mp w] with n a
  intro h
  apply a
  change (aeval (point (x n))).toRingHom _ = 0
  rw [←MvPolynomial.coeff_map]
  change (specialize (point (x n)) p).coeff m = 0
  rw [h]
  rfl

lemma avoid [∀ n,Fintype (T n)] [∀ n,Nonempty (T n)]
    (l : Tendsto (fun n : ℕ => n) u atTop)
    (x : ℕ → A → ℕ) (y : ∀ n,T n → H → ℕ)
    (v : AlgebraicIndependent ℚ (Z u x)) (h : ∀ n,Sparse (y n) n 2)
    (p : MvPolynomial (H ⊕ A) ℚ) (e : p ≠ 0) :
    ∀ᶠ n in u,∃ i : T n, aeval (Sum.elim (point (y n i)) (point (x n))) p ≠ 0 := by
  filter_upwards [survives x v p e,l.eventually
    (eventually_ge_atTop (sumAlgEquiv ℚ H A p).totalDegree)] with n b a
  have w := h n _ (specialize_box (point (x n)) p a) b
  by_contra! g
  have z : (univ.filter fun i => aeval (point (y n i)) (specialize (point (x n)) p) = 0) =
      (univ : Finset (T n)) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,iff_true]
    rw [←specialize_eval,g]
  rw [z,card_univ] at w
  have t : 0 < Fintype.card (T n) := Fintype.card_pos
  omega

#print axioms survives
#print axioms avoid
end
end SigmaPick
