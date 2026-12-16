import SigmaPickAvoid

/-! Choose a fresh row algebraically independent of any fixed finite independent set of earlier parameters. -/

namespace SigmaPick
noncomputable section
open Finset Filter MvPolynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {T : ℕ → Type} {H A : Type}
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog SigmaVojta
open SigmaPaint (Sparse point)
variable [Finite H] [Finite A] [∀ n,Fintype (T n)] [∀ n,Nonempty (T n)]

lemma augment (l : Tendsto (fun n : ℕ => n) u atTop)
    (x : ℕ → A → ℕ) (y : ∀ n,T n → H → ℕ)
    (v : AlgebraicIndependent ℚ (Z u x)) (h : ∀ n,Sparse (y n) n 2) :
    ∃ f : ∀ n,T n,AlgebraicIndependent ℚ (Z u (fun n => Sum.elim (y n (f n)) (x n))) := by
  let P := {p : MvPolynomial (H ⊕ A) ℚ // p ≠ 0}
  let W (n : ℕ) (i : T n) (p : P) :=
    aeval (point (Sum.elim (y n i) (x n))) p.val ≠ 0
  have a (s : Finset P) : ∀ᶠ n in u,∃ i,∀ p ∈ s,W n i p := by
    have g : (∏ p ∈ s,p.val) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => p.property
    filter_upwards [avoid l x y v h _ g] with n m
    obtain ⟨i,t⟩ := m
    have e : Sum.elim (point (y n i)) (point (x n)) =
        point (Sum.elim (y n i) (x n)) := by
      funext j
      cases j <;> rfl
    rw [e,map_prod] at t
    exact ⟨i,prod_ne_zero_iff.mp t⟩
  obtain ⟨f,b⟩ := diagonal l W a
  refine ⟨f,algebraicIndependent_iff.mpr fun p t => ?_⟩
  by_contra r
  rw [lift_eval] at t
  exact (mk_ne_zero.mpr (b ⟨p,r⟩)) t

#print axioms augment
end
end SigmaPick
