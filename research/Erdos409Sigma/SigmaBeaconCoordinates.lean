import SigmaBeaconSelect
import SigmaBeaconThird

/-! The selected ratio is a nonzero algebraic integer, and the entire triple is algebraic. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}

lemma picked (t : Point s p q r A Q R) (k : Chosen (A/p) (Q/q) (R/r) x y)
    (g : Same x y) : IsIntegral ℤ x := by
  refine integral g (fun V b => at_most_one V.valuation t ?_)
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl b
  · exact Or.inr (Or.inl b)
  exact Or.inr (Or.inr b)

lemma normalized (e : source a b c=1) (k : Chosen a b c x y)
    (g : Same x y) (u : IsIntegral ℤ x) :
    x≠0 ∧ IsAlgebraic ℚ a ∧ IsAlgebraic ℚ b ∧ IsAlgebraic ℚ c := by
  have h := (u.tower_top (A:=ℚ)).isAlgebraic
  have w := companion g h
  have n : a≠0 := left_ne_zero_of_mul_eq_one e
  have m : b*c≠0 := fun t => by simp [source,t] at e
  have l : b≠0 := left_ne_zero_of_mul m
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨n,h,w,fill_one e h w⟩
  · rw [source,mul_comm b _] at e
    exact ⟨n,h,fill_one (c:=b) e h w,w⟩
  exact ⟨l,fill_two e h w,h,w⟩

lemma restored (h : IsAlgebraic ℚ (x/p)) (g : p≠0) : IsIntegral ℚ x := by
  have c : (p:ℂ)≠0 := by exact_mod_cast g
  have l := h.mul (isAlgebraic_natCast (R:=ℚ) (A:=ℂ) p)
  rw [div_mul_cancel₀ _ c] at l
  exact isAlgebraic_iff_isIntegral.mp l

lemma coordinates (t : Point s p q r A Q R) (k : Chosen (A/p) (Q/q) (R/r) x y)
    (g : Same x y) : IsIntegral ℤ x ∧ x≠0 ∧ IsIntegral ℚ A ∧ IsIntegral ℚ Q ∧ IsIntegral ℚ R := by
  obtain ⟨a,b,c⟩ := t.good
  have h := picked t k g
  obtain ⟨e,u,w,l⟩ := normalized (ratio_product a.1.ne_zero b.1.ne_zero c.1.ne_zero t.input) k g h
  exact ⟨h,e,restored u a.1.ne_zero,restored w b.1.ne_zero,restored l c.1.ne_zero⟩

#print axioms picked
#print axioms normalized
#print axioms restored
#print axioms coordinates
end
end SigmaBeacon
