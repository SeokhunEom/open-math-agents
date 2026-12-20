import SigmaQuarticMarkIndependent

/-! Normalize the two-step conditions to a common threshold for the moving-curve estimate. -/

namespace SigmaQuarticMark
noncomputable section
open Finset Filter
open scoped Classical
open SigmaTables (Broad input constants)
open SigmaGenericPair (pair variableAt)
open SigmaOrbit (boundedHeight)
open SigmaLookup (rate)
variable {u : Ultrafilter ℕ} {N X T : ℕ → ℕ}
open SigmaDenominators
open SigmaUltralog (log_nat)
open SigmaBridge (Fit Path)
variable {A Q : ℕ → ℕ} {n x t q a y b : ℕ} {l : Tendsto N u atTop}

structure Step (n x t a q : ℕ) : Prop where
  top : 0< x
  base : 0< t
  other : x%4=1
  odd : Odd t
  prime : q.Prime
  high : n< q
  pos : 0< a
  cap : a*q^2≤ n^7
  eq : a*q^2+1=(x+1)*SigmaFourth.geom t
  next : q^2∣a ∨ (a.Prime ∧ n< a ∧ q≠a ∧
    ∃ b y : ℕ,0< b ∧ y.Prime ∧ n< y ∧ b*y^2≤ n^10 ∧
      b*y^2+1=(a+1)*(q^2+q+1))

lemma fifth (p : ∀ᶠ i in u,0< X i) (b : boundedHeight l (rate N) (variableAt u X)) :
    ∀ᶠ i in u,X i^5 ≤ N i^6 := by
  have h := fits_mk.mp b.2
  filter_upwards [p,h (1/5) (by norm_num),l.eventually (eventually_gt_atTop 0)]
    with i hi v pn
  rw [log_nat hi.ne',rate] at v
  suffices w : (X i:ℝ)^5 ≤ (N i:ℝ)^6 by exact_mod_cast w
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  push_cast
  linarith

set_option exponentiation.threshold 300 in
lemma Step.case (h : Step n x t a q) (g : SigmaSlab.Grid y n)
    (hx : x^5≤ n^6) (ht : t^5≤ n^6) : Case y (t,x) := by
  have p : 0< y := lt_of_lt_of_le (by decide) g.large
  have s (m : ℕ) (k : m^5≤ n^6) : m ≤ y^30 := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ)≠0) (Nat.zero_le _)
    exact (k.trans (Nat.pow_le_pow_left g.top 6)).trans_eq (by rw [←pow_mul,←pow_mul])
  refine ⟨h.base,h.top,h.odd,h.other,s _ ht,s _ hx,a,q,h.prime,g.bot.trans_lt h.high,h.pos,
    ?_,h.eq,?_⟩
  · exact (h.cap.trans (Nat.pow_le_pow_left g.top 7)).trans
      (by rw [←pow_mul,←pow_mul];exact Nat.pow_le_pow_right p (by decide))
  rcases h.next with j|⟨r,w,_,b,z,f,i,k,u,e⟩
  · exact .inl j
  refine .inr ⟨r,g.bot.trans_lt w,b*z^2,z,Nat.mul_pos f (pow_pos i.pos 2),?_,i,
    g.bot.trans_lt k,dvd_mul_left _ _,e⟩
  exact (u.trans (Nat.pow_le_pow_left g.top 10)).trans
    (by rw [←pow_mul,←pow_mul];exact Nat.pow_le_pow_right p (by decide))

#print axioms fifth
#print axioms Step.case
end
end SigmaQuarticMark
