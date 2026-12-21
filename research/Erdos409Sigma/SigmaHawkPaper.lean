import SigmaTinySplit

/-! Simultaneous rational square divisors without cancellation. -/

/-! For two proposed squares keep both numerators before rational cancellation. -/

namespace SigmaHawk
noncomputable section
open Filter Finset SigmaTiny
open scoped Classical
variable {K L a q r d m n b : ℕ} {x y z : ℚ}

lemma discard {a b m : ℕ} (p : a.Prime) (h : m^2 ∣ a*b^2) : m ∣ b := by
  induction m using Nat.strong_induction_on generalizing b with
  | h m ih =>
  by_cases z : m=0
  · subst m
    simpa [p.ne_zero] using h
  by_cases d : a ∣ m
  · have r : a ∣ b := by
      apply p.dvd_of_dvd_pow (n:=2)
      apply Nat.dvd_of_mul_dvd_mul_left p.pos
      rw [←sq]
      exact (pow_dvd_pow_of_dvd d 2).trans h
    obtain ⟨v,rfl⟩ := r
    obtain ⟨t,w⟩ := d
    have lt : t < m := by
      have : 0 < t := Nat.pos_of_ne_zero (by rintro rfl;simp [w] at z)
      exact (lt_mul_of_one_lt_left this p.one_lt).trans_eq w.symm
    rw [w] at h ⊢
    rw [mul_pow,mul_pow,mul_left_comm] at h
    exact mul_dvd_mul_left _ (ih t lt (Nat.dvd_of_mul_dvd_mul_left (pow_pos p.pos 2) h))
  exact (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    ((p.coprime_iff_not_dvd.mpr d).symm.pow_left 2 |>.dvd_of_dvd_mul_left h)


lemma clear (p : a.Prime) (h : x*(y*z)^2=(a:ℚ)*n^2) :
    y.num.natAbs*z.num.natAbs ∣ n*(x.den*y.den*z.den) := by
  have e : (x.num:ℚ)*((y.num:ℚ)*z.num)^2 =
      a*(n:ℚ)^2*(x.den*(y.den*z.den)^2:ℚ) := by
    have f : (x.den:ℚ)≠0 := by exact_mod_cast x.den_pos.ne'
    have g : (y.den:ℚ)≠0 := by exact_mod_cast y.den_pos.ne'
    have j : (z.den:ℚ)≠0 := by exact_mod_cast z.den_pos.ne'
    rw [←Rat.num_div_den x,←Rat.num_div_den y,←Rat.num_div_den z] at h
    field_simp at h
    linear_combination h
  have v : x.num*(y.num*z.num)^2 =
      (a:ℤ)*n^2*(x.den*(y.den*z.den)^2:ℤ) := by exact_mod_cast e
  have k := congrArg Int.natAbs v
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at k
  apply discard p
  refine ⟨x.num.natAbs*x.den,?_⟩
  rw [show a*(n*(x.den*y.den*z.den))^2=a*n^2*(x.den*(y.den*z.den)^2)*x.den by ring,←k]
  ring

#print axioms discard
#print axioms clear
end
end SigmaHawk

/-! A second large numerator prevents the first from taking both prime factors. -/

namespace SigmaHawk
noncomputable section
open Filter Finset SigmaTiny
open scoped Classical
variable {K L a q r d m n b : ℕ} {x y z : ℚ}

lemma left_out (p : 0< q) (v : m*n ∣ q*d) (b : 0< d) (g : d< n) : ¬q∣m := by
  rintro ⟨i,rfl⟩
  rw [mul_assoc] at v
  have e := dvd_trans (dvd_mul_left _ i) (Nat.dvd_of_mul_dvd_mul_left p v)
  exact g.not_ge (Nat.le_of_dvd b e)

lemma share (p : q.Prime) (t : r.Prime) (v : m*n ∣ q*r*d)
    (b : 0< d) (g : d< n) : m ∣ q*d ∨ m ∣ r*d := by
  have w := (dvd_mul_right m n).trans v
  rw [mul_assoc] at w
  by_cases c : q∣m
  · left
    have e := left_out (Nat.mul_pos p.pos t.pos) v b g
    obtain ⟨i,rfl⟩ := c
    have y : ¬r∣i := fun a => e (mul_dvd_mul_left _ a)
    exact mul_dvd_mul_left q ((t.coprime_iff_not_dvd.mpr y).symm.dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left p.pos w))
  exact .inr ((p.coprime_iff_not_dvd.mpr c).symm.dvd_of_dvd_mul_left w)

lemma solitary (p : q.Prime) (v : m*n ∣ q*d) (b : 0< d) (g : d< n) : m∣d :=
  (p.coprime_iff_not_dvd.mpr (left_out p.pos v b g)).symm.dvd_of_dvd_mul_left
    ((dvd_mul_right m n).trans v)

#print axioms left_out
#print axioms share
#print axioms solitary
end
end SigmaHawk

/-! Bounded denominators force a large double trial to use one prime per slot. -/

namespace SigmaHawk
noncomputable section
open Filter Finset SigmaTiny
open scoped Classical
variable {K L a q r d m n b : ℕ} {x y z : ℚ}

lemma small (v : y≠0) (w : y.den≤ L) (h : ¬Thin L y) : L< y.num.natAbs := by
  by_contra! g
  exact h ⟨_,_,Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr v),g,y.den_pos,w,signed y⟩

lemma parts (p : a.Prime) (v : 0< n) (h : x*(y*z)^2=(a:ℚ)*n^2)
    (d : x.den≤ K) (e : y.den≤ K) (f : z.den≤ K) (b : K^3≤ L)
    (w : ¬Thin L y) (g : ¬Thin L z) :
    y≠0 ∧ y.den≤ L ∧ L< y.num.natAbs ∧ L< z.num.natAbs ∧ x.den*y.den*z.den≤ L := by
  have a₁ := p.pos
  have r : y*z≠0 := by
    intro t
    rw [t,zero_pow (by decide : 2≠0),mul_zero] at h
    exact (by positivity : 0<(a:ℚ)*n^2).ne h
  have q : K≤ L := (Nat.le_self_pow (by decide : 3≠0) K).trans b
  exact ⟨left_ne_zero_of_mul r,e.trans q,small (left_ne_zero_of_mul r) (e.trans q) w,
    small (right_ne_zero_of_mul r) (f.trans q) g,
    (Nat.mul_le_mul (Nat.mul_le_mul d e) f).trans (by rwa [←sq,←pow_succ])⟩

theorem pair (p : a.Prime) (u : q.Prime) (t : r.Prime)
    (h : x*(y*z)^2=(a:ℚ)*((q*r:ℕ):ℚ)^2)
    (d : x.den≤ K) (e : y.den≤ K) (f : z.den≤ K) (b : K^3≤ L)
    (w : ¬Thin L y) (g : ¬Thin L z) :
    Thin L (y/q) ∨ Thin L (y/r) := by
  obtain ⟨i,j,_,l,c⟩ := parts p (Nat.mul_pos u.pos t.pos) h d e f b w g
  have a₁ := Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) z.den_pos
  rcases share u t (clear p h) a₁ (c.trans_lt l) with a|a
  · exact .inl ((SigmaTiny.split u i a a₁ c j).resolve_left w)
  exact .inr ((SigmaTiny.split t i a a₁ c j).resolve_left w)

theorem single (p : a.Prime) (u : q.Prime) (h : x*(y*z)^2=(a:ℚ)*q^2)
    (d : x.den≤ K) (e : y.den≤ K) (f : z.den≤ K) (b : K^3≤ L)
    (w : ¬Thin L y) (g : ¬Thin L z) : False := by
  obtain ⟨_,_,i,l,c⟩ := parts p u.pos h d e f b w g
  have a₁ := Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) z.den_pos
  exact i.not_ge ((Nat.le_of_dvd a₁ (solitary u (clear p h) a₁ (c.trans_lt l))).trans c)

#print axioms small
#print axioms parts
#print axioms pair
#print axioms single
end
end SigmaHawk
