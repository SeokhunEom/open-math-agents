import SigmaBeaconIntegral
import SigmaBeaconSmall

/-! A pair in the open disk follows the same direction in the weighted identities. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}

def Chosen {K : Type} (a b c x y : K) :=
  (x=a ∧ y=b) ∨ (x=a ∧ y=c) ∨ (x=b ∧ y=c)

lemma same (m : p≠0) (n : q≠0) (h : Linked L p q x y)
    (e : ‖x/p‖<1) (f : ‖y/q‖<1) : Same (x/p) (y/q) := by
  obtain ⟨i,j,g,k,_,_,t|t⟩ := h
  · refine ⟨i,j,g,k,?_⟩
    rw [div_pow,div_pow,div_eq_div_iff (by positivity) (by positivity),←t,mul_comm ((p:ℂ)^i)]
  have w : (x/p)^i*(y/q)^j=1 := by
    rw [div_pow,div_pow,div_mul_div_comm,div_eq_one_iff_eq (by positivity)]
    exact t.symm
  have a := pow_lt_one₀ (norm_nonneg _) e g.ne'
  have b := pow_lt_one₀ (norm_nonneg _) f k.ne'
  have l : ‖(x/p)^i*(y/q)^j‖<1 := by
    rw [norm_mul,norm_pow,norm_pow]
    exact (mul_le_of_le_one_left (by positivity) a.le).trans_lt b
  rw [w,norm_one] at l
  exact False.elim (lt_irrefl _ l)

lemma select (t : Point s p q r A Q R) (h : Size s p q r)
    (u : Linked L p q A Q) (k : Linked L p r A R) (w : Linked L q r Q R) :
    ∃ x y : ℂ, Chosen (A/p) (Q/q) (R/r) x y ∧ Same x y := by
  obtain ⟨a,b,c⟩ := t.good
  rcases small t h with ⟨l,f⟩|⟨l,f⟩|⟨l,f⟩
  · exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,same a.1.ne_zero b.1.ne_zero u l f⟩
  · exact ⟨_,_,Or.inr (Or.inl ⟨rfl,rfl⟩),same a.1.ne_zero c.1.ne_zero k l f⟩
  exact ⟨_,_,Or.inr (Or.inr ⟨rfl,rfl⟩),same b.1.ne_zero c.1.ne_zero w l f⟩

#print axioms same
#print axioms select
end
end SigmaBeacon
