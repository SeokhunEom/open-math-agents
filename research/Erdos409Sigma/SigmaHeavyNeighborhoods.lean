import SigmaHeavyPatch

/-! Extract more than M disjoint good blocks at a uniform height, length and threshold. -/

namespace SigmaHeavy
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}

def Many (M B H : ℕ) (x : ℕ → ℕ) (b n : ℕ) :=
  ∃ c : ℕ,b≤ c ∧ c+2*M*(3*H+3)≤ n ∧
    M < ((range (2*M)).filter fun i => Patch M B H x (c+i*(3*H+3))).card

theorem neighborhoods (d : ℕ) (e : 0< d) :
    ∃ T : ℕ,∀ H≥ T,∀ M≥3,∀ B : ℕ,H^d≤ M^7 → H^d≤ B*M^4 →
      ∀ x : ℕ → ℕ,Chain x → ∀ b n : ℕ,b+H*(2*M*(3*H+3))≤ n → x n≤ H^d →
      Many M B H x b n := by
  obtain ⟨t,w⟩ := patch d e
  obtain ⟨r,f⟩ := eventually_atTop.1 (exponential d)
  refine ⟨max t r,fun H h M m B a y x s b n v p => ?_⟩
  let W := 3*H+3
  let R := 2*M*W
  have c : x (b+H*R)<2^H := ((s.inc.monotone v).trans p).trans_lt (f H (by omega))
  obtain ⟨j,g,k⟩ := double s c
  have z : b+j*R+R ≤ n := by
    rw [add_assoc,←Nat.succ_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right R g) _).trans v
  rw [Nat.succ_mul,←add_assoc] at k
  refine ⟨b+j*R,Nat.le_add_right _ _,z,lt_of_lt_of_le
    (blocks (L:=W) (M:=M) s (by omega) k) (card_le_card ?_)⟩
  intro i u
  obtain ⟨i₀,q⟩ := mem_filter.mp u
  have g₁ : i<2*M := mem_range.mp i₀
  have v₁ : b+j*R+i*W+W≤ n := by
    rw [add_assoc (b+j*R),←Nat.succ_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right W g₁) _).trans z
  exact mem_filter.mpr ⟨i₀,w H (by omega) M m B a y x s _ ((s.inc.monotone v₁).trans p) q⟩

#print axioms neighborhoods
end
end SigmaHeavy
