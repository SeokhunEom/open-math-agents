import SigmaHeavyCharge

/-! More than H^k terms have two large factors in their square part on every sufficiently long polynomially bounded segment. -/

namespace SigmaHeavy
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}

lemma enough (g : 4≤ H) (k : ℕ) :
    H*(2*H^k*(H+2)) ≤ H^(k+3) := by
  calc
    _ = H^(k+1)*(2*(H+2)) := by rw [pow_succ];ring
    _ ≤ H^(k+1)*H^2 := Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := (pow_add H (k+1) 2).symm

theorem visits (d k : ℕ) (e : 0< d) (p : 0< k) :
    ∃ T : ℕ,∀ H≥ T,∀ x : ℕ → ℕ,Chain x → ∀ b : ℕ,x (b+H^(k+3))≤ H^d →
      H^k < hits (H^k) x b (b+H^(k+3)) := by
  obtain ⟨t,z⟩ := interval d e
  obtain ⟨m,a⟩ := eventually_atTop.1 (exponential d)
  refine ⟨max 4 (max t m),fun H g x s b v => ?_⟩
  let M := H^k
  let R := 2*M*(H+2)
  have u : H*R ≤ H^(k+3) := enough (by omega) k
  have y : x (b+H*R) < 2^H := ((s.inc.monotone (Nat.add_le_add_left u b)).trans v).trans_lt
    (a H (by omega))
  obtain ⟨j,q,r⟩ := double s y
  have c : b+j*R+R ≤ b+H^(k+3) := by
    rw [add_assoc,←Nat.succ_mul]
    exact Nat.add_le_add_left ((Nat.mul_le_mul_right R q).trans u) _
  rw [Nat.succ_mul,←add_assoc] at r
  have f : 3≤ M := (show 3≤ H by omega).trans (Nat.le_self_pow p.ne' H)
  refine lt_of_lt_of_le (frequent (b:=b+j*R) (L:=H+2) (M:=M) s (by omega) r ?_)
    (cover (Nat.le_add_right _ _) c)
  intro i h o
  apply nonempty
  apply z H (by omega) M f x s _ _ o
  apply le_trans _ v
  apply s.inc.monotone
  rw [add_assoc (b+j*R),←Nat.succ_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _).trans c

#print axioms enough
#print axioms visits
end
end SigmaHeavy
