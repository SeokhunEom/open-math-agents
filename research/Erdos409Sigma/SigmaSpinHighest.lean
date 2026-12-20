import SigmaSpinVertex

/-! Select an orientation in which the unique highest surviving term is nonconstant. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {A Q T : Prop} {s c a : ℚ} {n m k : ℕ} {i j : Cube 2}

lemma peak_rate (c s : ℚ) (i : Cube 2) :
    c*rate s i = i.1.val*(c*(-2*(1+s))) + i.2.1.val*c + i.2.2.val*(c*s) := by
  unfold rate left right
  push_cast
  ring

lemma peak_only (d : c≠0) (s₀ : s≠0) (s₁ : 1+s≠0) (m : i∈terms)
    (v : survives A Q T i) (e : rate s i=rate s (peak A Q T c s)) :
    i=peak A Q T c s := by
  obtain ⟨a,b⟩ := top_weight (mul_ne_zero d (mul_ne_zero (by norm_num) s₁) :
    c*(-2*(1+s))≠0) (support m).1 v.1
  obtain ⟨p,q⟩ := top_weight d (Nat.le_of_lt_succ i.2.1.isLt) v.2.1
  obtain ⟨r,t⟩ := top_weight (mul_ne_zero d s₀) (Nat.le_of_lt_succ i.2.2.isLt) v.2.2
  have h := congrArg (c*·) e
  rw [peak_rate,peak_rate] at h
  simp only [peak] at h
  exact Prod.ext (Fin.ext (b (by linarith))) (Prod.ext (Fin.ext (q (by linarith)))
    (Fin.ext (t (by linarith))))

lemma orient (e : Q ∨ T) (s₀ : s≠0) (A : Prop) :
    ∃ c : ℚ, c≠0 ∧ peak A Q T c s∈terms := by
  have x : ∃ c : ℚ, c≠0 ∧
      (0< topPower Q 2 c ∨ 0< topPower T 2 (c*s)) := by
    rcases e with e|e
    · exact ⟨1,one_ne_zero,.inl (top_pos e zero_lt_one (by decide))⟩
    exact ⟨s,s₀,.inr (top_pos e (mul_self_pos.mpr s₀) (by decide))⟩
  obtain ⟨c,g,z⟩ := x
  refine ⟨c,g,Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,top_le⟩⟩⟩
  intro w
  rcases z with z|z
  · have h : 0<(peak A Q T c s).2.1.val := z
    rw [w] at h
    exact Nat.lt_irrefl _ h
  have h : 0<(peak A Q T c s).2.2.val := z
  rw [w] at h
  exact Nat.lt_irrefl _ h

#print axioms peak_rate
#print axioms peak_only
#print axioms orient
end
end SigmaSpin
