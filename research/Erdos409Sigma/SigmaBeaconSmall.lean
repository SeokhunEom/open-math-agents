import SigmaBeaconAtMost

/-! The complex estimate puts two ratios inside the open unit disk, irrespective of the relative sizes of the primes. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}

def Small (x y z : ℂ) :=
  (‖x‖<1 ∧ ‖y‖<1) ∨ (‖x‖<1 ∧ ‖z‖<1) ∨ (‖y‖<1 ∧ ‖z‖<1)

lemma inward (h : Ready s p) (l : Near 1 x) : ‖x/p‖<1 := by
  have g : (2:ℝ)< p := by
    have a := h.2
    unfold limit at a
    exact_mod_cast (by omega : 2< p)
  have k : ‖x‖≤2 := by
    unfold Near gap at l
    rw [one_mul,abs_le] at l
    linarith
  rw [norm_div,Complex.norm_natCast]
  exact (div_lt_one₀ (by linarith : (0:ℝ)< p)).mpr (k.trans_lt g)

def Size (s : ℚ) (p q r : ℕ) :=
  (threshold (s:ℂ)*1)^3 < ‖source (p:ℂ) q r‖

lemma small (t : Point s p q r A Q R) (h : Size s p q r) :
    Small (A/p) (Q/q) (R/r) := by
  unfold Size threshold at h
  rw [←t.input] at h
  have x : (s:ℂ)≠0 := by exact_mod_cast t.live.1
  have y : 1+(s:ℂ)≠0 := by exact_mod_cast t.live.2
  have z : (-2:ℂ)*(1+(s:ℂ))≠0 := mul_ne_zero (by norm_num) y
  obtain ⟨a,b,c⟩ := t.good
  rcases pair t.output z one_ne_zero x (weights t.output t.tangent) le_rfl h with
    ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact Or.inl ⟨inward a i,inward b j⟩
  · exact Or.inr (Or.inl ⟨inward a i,inward c j⟩)
  exact Or.inr (Or.inr ⟨inward b i,inward c j⟩)

#print axioms inward
#print axioms small
end
end SigmaBeacon
