import SigmaCragAll

/-! For two separable factors the weighted derivative cannot cancel at a
point forced out of the valuation ring by a multiplicative constraint. -/

namespace SigmaFlint
noncomputable section
open Polynomial Finset
variable {K R Γ : Type} [Field K] [Field R] [CharZero R]
  [LinearOrderedCommGroupWithZero Γ]
variable {P Q : ℚ[X]} {k : ℕ}

section
variable (ν : Valuation R Γ) [ν.IsTrivialOn ℚ] {x : R}

lemma integral (h : ν x≤1) (P : ℚ[X]) : ν (aeval x P)≤1 := by
  rw [P.as_sum_range_C_mul_X_pow,map_sum]
  apply ν.map_sum_le
  intro i _
  rw [map_mul,aeval_C,map_pow,aeval_X,map_mul,map_pow]
  exact (mul_le_of_le_one_left zero_le
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one ν _)).trans (pow_le_one₀ zero_le h)

lemma high (d : 0<P.natDegree) (h : 1<ν x) :
    1<ν (aeval x P) ∧ ν (x*aeval x (derivative P))≤ν (aeval x P) := by
  have p : P≠0 := by intro e;simp [e] at d
  rw [valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ h p]
  refine ⟨one_lt_pow₀ h d.ne',?_⟩
  by_cases g : derivative P=0
  · simp [g]
  rw [map_mul,valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ h g,
    ←pow_succ']
  exact pow_le_pow_right₀ h.le (natDegree_derivative_lt d.ne')

lemma coprime_value (h : ν x≤1) (g : ν (aeval x P)<1) (c : IsCoprime P Q) :
    ν (aeval x Q)=1 := by
  apply le_antisymm (integral ν h Q)
  by_contra! t
  obtain ⟨a,b,f⟩ := c
  have u : ν (aeval x (a*P+b*Q))<1 := by
    rw [map_add,map_mul,map_mul]
    apply ν.map_add_lt
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (integral ν h a)).trans_lt g
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (integral ν h b)).trans_lt t
  rw [f,map_one,map_one] at u
  exact lt_irrefl _ u

lemma low (d : 0<P.natDegree) (s : P.Separable) (c : P.coeff 0≠0)
    (h : ν (aeval x P)<1) : ν (x*aeval x (derivative P))=1 := by
  have i : ν x≤1 := le_of_not_gt fun t => h.not_ge (high ν d t).1.le
  have j : IsCoprime (X : ℚ[X]) P :=
    irreducible_X.coprime_iff_not_dvd.mpr (fun e => c (X_dvd_iff.mp e))
  simpa only [map_mul,aeval_X] using coprime_value ν i h (j.symm.mul_right s)

end

lemma clash {p q z w c : Γ} (h : 1≤c) (e : c*p*q=1)
    (k : z*q=p*w) (a : 1<p ∧ z≤p) (b : q<1 → w=1) : False := by
  have i : q<1 := by
    by_contra! j
    have y : p≤c*p*q := (le_mul_of_one_le_left zero_le h).trans (le_mul_of_one_le_right zero_le j)
    exact a.1.not_ge (y.trans e.le)
  rw [b i,mul_one] at k
  have u : p*q<p := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left i (zero_lt_one.trans a.1)
  exact u.not_ge (k.symm.le.trans (mul_le_mul_of_nonneg_right a.2 zero_le))

section
variable (ν : Valuation R Γ) [ν.IsTrivialOn ℚ] {C A T : R}

lemma direct (hk : 0<k) (dp : 0<P.natDegree) (dq : 0<Q.natDegree)
    (sp : P.Separable) (sq : Q.Separable) (cp : P.coeff 0≠0) (cq : Q.coeff 0≠0)
    (c : 1≤ν C) (x : 1<ν (A*T^k)) (f : C*aeval A P*aeval T Q=1) :
    0≠ -(k:R)*A*aeval A (derivative P)*aeval T Q + aeval A P*(T*aeval T (derivative Q)) := by
  intro bad
  have eq := bad.symm
  rw [neg_mul,neg_mul,neg_mul,neg_add_eq_zero,mul_assoc (k:R) A] at eq
  have y := congrArg ν eq
  have u : ν (k:R)=1 := by
    simpa using Valuation.IsTrivialOn.eq_one (v:=ν) (k:ℚ) (by exact_mod_cast hk.ne')
  rw [map_mul,map_mul,u,one_mul,map_mul ν (aeval A P)] at y
  have g := congrArg ν f
  rw [map_mul,map_mul,map_one] at g
  by_cases a : 1<ν A
  · exact clash c g y (high ν dp a) (low ν dq sq cq)
  have t : 1<ν T := by
    by_contra! b
    rw [map_mul,map_pow] at x
    exact x.not_ge ((mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le b)).trans
      (le_of_not_gt a))
  rw [mul_right_comm] at g
  rw [mul_comm (ν (A*aeval A (derivative P))),mul_comm (ν (aeval A P))] at y
  exact clash c g y.symm (high ν dq t) (low ν dp sp cp)

end

theorem critical {C X : K} {A T : R} (ν : Valuation K Γ)
    (w : ∀ r : ℚ,r≠0 → ν (r:K)=1) (φ : K →+* R)
    (hk : 0<k) (dp : 0<P.natDegree) (dq : 0<Q.natDegree)
    (sp : P.Separable) (sq : Q.Separable) (cp : P.coeff 0≠0) (cq : Q.coeff 0≠0)
    (c : 1≤ν C) (x : 1<ν X) (e : φ X=A*T^k) (f : φ C*aeval A P*aeval T Q=1) :
    0≠ -(k:R)*A*aeval A (derivative P)*aeval T Q + aeval A P*(T*aeval T (derivative Q)) := by
  obtain ⟨B,g,j⟩ := SigmaHemlock.prolong ν φ
  let _ : B.valuation.IsTrivialOn ℚ := ⟨fun r h => by simpa using g _ (w r h)⟩
  have y : 1≤B.valuation (φ C) := by
    rcases c.eq_or_lt with a|a
    · exact (g C a.symm).ge
    exact (show 1<B.valuation (φ C) by simpa using j 1 C (by rwa [map_one])).le
  have z : 1<B.valuation (A*T^k) := by
    rw [←e]
    simpa using j 1 X (by rwa [map_one])
  exact direct B.valuation hk dp dq sp sq cp cq y z f

#print axioms integral
#print axioms high
#print axioms coprime_value
#print axioms low
#print axioms clash
#print axioms direct
#print axioms critical

end
end SigmaFlint

