import SigmaPivotsField

/-! Select points avoiding finite lists. It suffices that there is no common equation of bounded degree. -/

namespace SigmaWide
noncomputable section
open Finset Filter MvPolynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {T : ℕ → Type} {H A : Type}
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog SigmaVojta
open SigmaPaint (point)
open SigmaPick (specialize specialize_eval specialize_box survives diagonal lift_eval split split_injective)

def Wide {T H : Type} (y : T → H → ℕ) (n : ℕ) :=
  ∀ p : MvPolynomial H ℚ,p ∈ restrictDegree H ℚ n → p ≠ 0 →
    ∃ i, aeval (point (y i)) p ≠ 0

variable [Finite H] [Finite A] [∀ n,Nonempty (T n)]

omit [Finite H] [Finite A] [∀ n,Nonempty (T n)] in
lemma avoid (l : Tendsto (fun n : ℕ => n) u atTop)
    (x : ℕ → A → ℕ) (y : ∀ n,T n → H → ℕ)
    (v : AlgebraicIndependent ℚ (Z u x)) (h : ∀ n,Wide (y n) n)
    (p : MvPolynomial (H ⊕ A) ℚ) (e : p ≠ 0) :
    ∀ᶠ n in u,∃ i : T n, aeval (Sum.elim (point (y n i)) (point (x n))) p ≠ 0 := by
  filter_upwards [survives x v p e,l.eventually
    (eventually_ge_atTop (sumAlgEquiv ℚ H A p).totalDegree)] with n b a
  obtain ⟨i,w⟩ := h n _ (specialize_box (point (x n)) p a) b
  exact ⟨i,by rw [specialize_eval];exact w⟩

lemma augment (l : Tendsto (fun n : ℕ => n) u atTop)
    (x : ℕ → A → ℕ) (y : ∀ n,T n → H → ℕ)
    (v : AlgebraicIndependent ℚ (Z u x)) (h : ∀ n,Wide (y n) n) :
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

#print axioms avoid
#print axioms augment
end
end SigmaWide
