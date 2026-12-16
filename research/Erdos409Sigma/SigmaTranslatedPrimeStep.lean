import SigmaFlatCoverPrograms

/-! A linear polynomial taking large prime values at consecutive integers has slope larger in absolute value than the length minus one. -/

namespace SigmaTranslatedPrime
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

def Large (p : ℕ) (f : ℚ[X]) :=
  ∀ i ≤ p,∃ v : ℕ,v.Prime ∧ p+1<v ∧ f.eval (i:ℚ)=v

lemma Large.positive (v : Large p f) : 1 < f.eval 0 := by
  obtain ⟨n,h,_,e⟩ := v 0 (Nat.zero_le _)
  rw [Nat.cast_zero] at e
  rw [e]
  exact_mod_cast h.one_lt

lemma Large.nonzero (v : Large p f) : f≠0 := by
  intro h
  have t := v.positive
  norm_num [h] at t

lemma Large.obstruction (v : Large p f) (w : 0<k) (t : k ≤ p)
    (e : (∀ i : ℕ,f.eval (i:ℚ)=f.eval 0+k*i) ∨
      (∀ i : ℕ,f.eval (i:ℚ)=f.eval 0-k*i)) : False := by
  obtain ⟨a,_,_,h⟩ := v 0 (Nat.zero_le _)
  rw [Nat.cast_zero] at h
  let M := k+1
  let _ : NeZero M := ⟨Nat.succ_ne_zero _⟩
  have u : (k:ZMod M) = -1 := eq_neg_of_add_eq_zero_left (by
    rw [←Nat.cast_add_one]; exact ZMod.natCast_self M)
  obtain ⟨z,y⟩ : ∃ z : ZMod M,∀ i : ℕ,(i:ZMod M)=z →
      ∀ n : ℕ,f.eval (i:ℚ)=n → (n:ZMod M)=0 := by
    rcases e with l|l
    · refine ⟨a,fun i r n d => ?_⟩
      rw [l,h] at d
      have b : a+k*i=n := by exact_mod_cast d
      rw [←b,Nat.cast_add,Nat.cast_mul,u,r]
      ring
    · refine ⟨-(a:ZMod M),fun i r n d => ?_⟩
      rw [l,h,sub_eq_iff_eq_add] at d
      have b : a=n+k*i := by exact_mod_cast d
      have c := congrArg (fun x : ℕ => (x:ZMod M)) b
      simp only [Nat.cast_add,Nat.cast_mul,u,r] at c
      linear_combination -c
  have d : z.val < k+1 := ZMod.val_lt z
  obtain ⟨n,s,b,c⟩ := v z.val (by omega)
  have j : M∣n := (ZMod.natCast_eq_zero_iff n M).mp (y _ (ZMod.natCast_zmod_val z) _ c)
  have x := s.eq_one_or_self_of_dvd _ j
  unfold M at x
  omega

#print axioms Large.positive
#print axioms Large.nonzero
#print axioms Large.obstruction
end
end SigmaTranslatedPrime
