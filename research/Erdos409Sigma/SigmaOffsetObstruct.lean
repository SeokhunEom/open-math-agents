import SigmaOffsetAdvance

/-! The two initial affine links suffice to start the lift. The last two steps only propagate the integral coefficients. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
open SigmaAffineLift.Change
variable {R a b : ℤ} {K i N : ℕ} {U V : ℕ → ℤ} {L : ℕ → Change} {A₀ Q₀ : ℕ → ℕ}
set_option exponentiation.threshold 5000
variable {x₀ c s : ℤ} {j k : ℕ} {f g : Fin 4 → ℤ}

lemma propagate (p : Path 4 R U V L) (i : ℕ) (v : i < 4)
    (t : k+20 < 2048) (w : |U (i+1)-U i| ≤ R)
    (m : Local R k (U i) (V i) x₀ f) :
    ∃ g,Local R (k+20) (U (i+1)) (V (i+1)) x₀ g ∧
      Jump (liftDelta x₀ f) (liftDelta x₀ g) ((U i:ℚ)-U (i+1)) :=
  m.advance t (p.row i v) (p.sample i v.le) (p.sample (i+1) v) w

theorem obstruct (p : Path 4 R U V L) (w : ∀ i < 4,|U (i+1)-U i| ≤ R) : False := by
  obtain ⟨x,f,a⟩ := Path.at_index (K:=2) p (Nat.zero_le _)
  have z : Local R 512 (U 0) (V 0) x f := ⟨a.den,a.ne,a.coef,a.value⟩
  obtain ⟨_,b,t₀⟩ := propagate p 0 (by decide) (by decide : 512+20 < 2048) (w 0 (by decide)) z
  obtain ⟨_,c,t₁⟩ := propagate p 1 (by decide) (by decide : 532+20 < 2048) (w 1 (by decide)) b
  obtain ⟨_,d,t₂⟩ := propagate p 2 (by decide) (by decide : 552+20 < 2048) (w 2 (by decide)) c
  obtain ⟨_,_,t₃⟩ := propagate p 3 (by decide) (by decide : 572+20 < 2048) (w 3 (by decide)) d
  have n := four t₀ t₁ t₂ t₃ (U 0)
  rw [liftDelta,delta_eval (degree x f a.ne),a.point] at n
  have eq : V 0= -U 0 := by exact_mod_cast n
  have i := p.sample 0 (by decide)
  have := i.base3
  have := i.coef3
  omega

#print axioms propagate
#print axioms obstruct
end
end SigmaOffset
