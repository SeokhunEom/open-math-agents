import SigmaHeavySplit

/-! A rough nonsquare either has one repeated prime or has two large factors in its square part. -/

namespace SigmaHeavy
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}

lemma high (h : Rough M n) (p : a.Prime) (r : a%12=1)
    (y : Odd e) (b : 5≤ e) (nz : n≠0) (z : n=a^e*u^2) : Deep M n := by
  obtain ⟨t,rfl⟩ := y
  have t₁ : 0< t-1 := by omega
  have g : M< a := h _ p.one_lt (by rw [z];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  have up : 0< u := by
    by_contra! e
    rw [show u=0 by omega] at z
    simp [z] at nz
  refine ⟨h,a,a,a^(t-1)*u,p,r,g,g,g.trans_le
    ((Nat.le_self_pow t₁.ne' a).trans (Nat.le_mul_of_pos_right _ up)),?_⟩
  rw [←mul_assoc a,←pow_succ',Nat.sub_add_cancel (show 1≤ t by omega),z,mul_pow,
    ←pow_mul,pow_succ',mul_comm 2 t,mul_assoc]

theorem shape (s : Chain x) (i : ℕ) (m : 3≤ M) (h : Rough M (x i))
    (t : Rough M (x (i+1))) : Simple (x i) ∨ Deep M (x i) := by
  have nz : x i≠0 := by have := s.gt i;omega
  have step : σ 1 (x i)-1=x (i+1) := by rw [←s.edge,Nat.add_sub_cancel]
  have nxt : Allowed (σ 1 (x i)-1) := step.symm ▸ s.allowed (i+1)
  have nonsq : ¬IsSquare (x i) := by
    rintro ⟨w,z⟩
    rw [←sq] at z
    have p : 0< w := Nat.pos_of_ne_zero (by intro v; simp [v] at z;contradiction)
    have e := even_iff_two_dvd.mp (even_step_square p)
    rw [←z,step] at e
    have := t 2 (by decide) e
    omega
  obtain ⟨a,e,u,p,r,v,c,z,_,y⟩ := normal_form nz (s.allowed i) nxt nonsq
  by_cases b : e=1
  · rw [b,pow_one] at z
    have g : 1< u := by
      by_contra! f
      interval_cases u
      · simp [z] at nz
      · apply s.np i
        simpa [z] using p
    by_cases q : u.Prime
    · have w : M< u := h _ g (by rw [z];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
      have f : ¬3∣u := by
        intro a
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three q).mp a
        omega
      refine .inl ⟨a,u,p,q,fun k => p.coprime_iff_not_dvd.mp c (k ▸ dvd_refl _),?_,z⟩
      by_contra v₁
      have rem : u%3=1 := by omega
      apply no_three nz nxt
      rw [z,step_formula p q c]
      apply dvd_mul_of_dvd_right
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (u^2) u,Nat.pow_mod,rem]
    exact .inr (square_part h p r g z q)
  exact .inr (high h p r y (by omega) nz z)

#print axioms high
#print axioms shape
end
end SigmaHeavy
