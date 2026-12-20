import SigmaPackBoxLinear

/-! Every rational collision on the generators propagates simultaneously to each fixed element of their span. -/

namespace SigmaPackBox
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog
open scoped Classical
open SigmaVojta SigmaTables
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I : Type} {d : ℕ} {B K : ℕ → ℕ} {x : U u}

def row (f : Fin d → U u →ₗ[constants l] U u) (x : U u) (n : ℕ) (j : Fin d) := (f j x).rep n

lemma propagate (f : Fin d → U u →ₗ[constants l] U u) {s : I → U u}
    (h : x∈Submodule.span (constants l) (Set.range s)) :
    ∀ᶠ n in u,∀ a b : Fin d → ℕ,
      (∀ j,linear (row f (s j) n) a=linear (row f (s j) n) b) →
        linear (row f x n) a=linear (row f x n) b := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨j,rfl⟩ := h
    exact .of_forall fun _ _ _ h => h j
  | zero =>
    have e : ∀ᶠ n in u,∀ j,row f 0 n j=0 := by
      rw [eventually_all]
      exact fun j => mk_eq_zero.mp (show liftQ u (f j 0).rep=0 by rw [mk_rep,map_zero])
    filter_upwards [e] with n t a b _
    simp [linear,t]
  | add x y _ _ i j =>
    have e : ∀ᶠ n in u,∀ k,row f (x+y) n k=row f x n k+row f y n k := by
      rw [eventually_all]
      intro k
      have v := mk_rep (f k (x+y))
      conv_rhs at v => rw [map_add,←mk_rep (f k x),←mk_rep (f k y),←map_add]
      exact mk_eq_mk.mp v
    filter_upwards [e,i,j] with n h p q a b w
    rw [funext h]
    exact (linear_transfer (c:=1) (p a b w) (q a b w)).1
  | smul c x _ i =>
    have e : ∀ᶠ n in u,∀ k,row f (c • x) n k=(c:U u).rep n*row f x n k := by
      rw [eventually_all]
      intro k
      have v := mk_rep (f k (c • x))
      conv_rhs at v => rw [map_smul]
      change liftQ u (f k (c • x)).rep = (c:U u)*f k x at v
      conv_rhs at v => rw [←mk_rep (c:U u),←mk_rep (f k x),←map_mul]
      exact mk_eq_mk.mp v
    filter_upwards [e,i] with n h p a b w
    rw [funext h]
    exact (linear_transfer (p a b w) (p a b w)).2

#print axioms propagate
end
end SigmaPackBox
