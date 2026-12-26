import SigmaCragAll
import SigmaOutcropAll

/-! With three successive square cuts each large numerator has to use
one prime from the square part. Repetitions count with multiplicity. -/

namespace SigmaShale
noncomputable section
open Filter Finset SigmaTiny
open scoped Classical
variable {K L a q r s d m n b j : ℕ} {x y z t : ℚ}

lemma clear (p : a.Prime) (h : x*(y*z*t)^2=(a:ℚ)*n^2) :
    y.num.natAbs*z.num.natAbs*t.num.natAbs ∣ n*(x.den*y.den*z.den*t.den) := by
  have e : (x.num:ℚ)*((y.num:ℚ)*z.num*t.num)^2 =
      a*(n:ℚ)^2*(x.den*(y.den*z.den*t.den)^2:ℚ) := by
    have f : (x.den:ℚ)≠0 := by exact_mod_cast x.den_pos.ne'
    have g : (y.den:ℚ)≠0 := by exact_mod_cast y.den_pos.ne'
    have k : (z.den:ℚ)≠0 := by exact_mod_cast z.den_pos.ne'
    have q : (t.den:ℚ)≠0 := by exact_mod_cast t.den_pos.ne'
    rw [←Rat.num_div_den x,←Rat.num_div_den y,←Rat.num_div_den z,←Rat.num_div_den t] at h
    field_simp at h
    linear_combination h
  have v : x.num*(y.num*z.num*t.num)^2 =
      (a:ℤ)*n^2*(x.den*(y.den*z.den*t.den)^2:ℤ) := by exact_mod_cast e
  have k := congrArg Int.natAbs v
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at k
  apply SigmaHawk.discard p
  refine ⟨x.num.natAbs*x.den,?_⟩
  rw [show a*(n*(x.den*y.den*z.den*t.den))^2=
    a*n^2*(x.den*(y.den*z.den*t.den)^2)*x.den by ring,←k]
  ring

lemma exclude (p : q.Prime) (t : r.Prime) (v : m*n*j∣q*r*d)
    (b : 0< d) (g : d<n) (h : d<j) : ¬q∣m := by
  rintro ⟨s,rfl⟩
  rw [mul_assoc q s n,mul_assoc q (s*n) j,mul_assoc s n j,mul_assoc q r d] at v
  have i := Nat.dvd_of_mul_dvd_mul_left p.pos v
  have k := SigmaHawk.solitary t ((dvd_mul_left (n*j) s).trans i) b h
  exact g.not_ge (Nat.le_of_dvd b k)

lemma reserved (p : q.Prime) (t : r.Prime) (v : m*n*j∣q*r*d)
    (b : 0< d) (g : d<n) (h : d<j) : m∣d := by
  have u := exclude p t v b g h
  have w := exclude t p (by rwa [mul_comm r q]) b g h
  have s := (dvd_mul_right m n).trans ((dvd_mul_right _ j).trans v)
  have c := ((p.coprime_iff_not_dvd.mpr u).mul_left (t.coprime_iff_not_dvd.mpr w)).symm
  exact c.dvd_of_dvd_mul_left s

lemma share (p : q.Prime) (t : r.Prime) (f : s.Prime) (v : m*n*j∣q*r*s*d)
    (b : 0< d) (g : d<n) (h : d<j) : m∣q*d ∨ m∣r*d ∨ m∣s*d := by
  by_cases u : q∣m
  · obtain ⟨i,rfl⟩ := u
    rw [mul_assoc q i n,mul_assoc q (i*n) j,mul_assoc q r s,mul_assoc q (r*s) d] at v
    exact .inl (mul_dvd_mul_left _ (reserved t f (Nat.dvd_of_mul_dvd_mul_left p.pos v) b g h))
  by_cases w : r∣m
  · obtain ⟨i,rfl⟩ := w
    rw [mul_comm q r,mul_assoc r i n,mul_assoc r (i*n) j,mul_assoc r q s,
      mul_assoc r (q*s) d] at v
    exact .inr (.inl (mul_dvd_mul_left _ (reserved p f (Nat.dvd_of_mul_dvd_mul_left t.pos v) b g h)))
  have z := (dvd_mul_right m n).trans ((dvd_mul_right _ j).trans v)
  rw [mul_assoc (q*r)] at z
  have c := ((p.coprime_iff_not_dvd.mpr u).mul_left (t.coprime_iff_not_dvd.mpr w)).symm
  exact .inr (.inr (c.dvd_of_dvd_mul_left z))

lemma parts (p : a.Prime) (v : 0< n) (h : x*(y*z*t)^2=(a:ℚ)*n^2)
    (d : x.den≤ K) (e : y.den≤ K) (f : z.den≤ K) (i : t.den≤ K) (b : K^4≤ L)
    (w : ¬Thin L y) (g : ¬Thin L z) (j : ¬Thin L t) :
    y≠0 ∧ y.den≤ L ∧ L< y.num.natAbs ∧ L< z.num.natAbs ∧ L< t.num.natAbs ∧
      0<x.den*y.den*z.den*t.den ∧ x.den*y.den*z.den*t.den≤ L := by
  have a₁ := p.pos
  have r : y*z*t≠0 := by
    intro t
    rw [t,zero_pow (by decide : 2≠0),mul_zero] at h
    exact (by positivity : 0<(a:ℚ)*n^2).ne h
  have q : K≤ L := (Nat.le_self_pow (by decide : 4≠0) K).trans b
  have y₀ := left_ne_zero_of_mul (left_ne_zero_of_mul r)
  have z₀ := right_ne_zero_of_mul (left_ne_zero_of_mul r)
  refine ⟨y₀,e.trans q,SigmaHawk.small y₀ (e.trans q) w,SigmaHawk.small z₀ (f.trans q) g,
    SigmaHawk.small (right_ne_zero_of_mul r) (i.trans q) j,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) z.den_pos) t.den_pos,?_⟩
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul d e) f) i).trans
    ((show K*K*K*K=K^4 by ring).le.trans b)

theorem three (p : a.Prime) (u : q.Prime) (v : r.Prime) (w : s.Prime)
    (h : x*(y*z*t)^2=(a:ℚ)*((q*r*s:ℕ):ℚ)^2)
    (d : x.den≤ K) (e : y.den≤ K) (f : z.den≤ K) (i : t.den≤ K) (b : K^4≤ L)
    (c : ¬Thin L y) (g : ¬Thin L z) (j : ¬Thin L t) :
    Thin L (y/q) ∨ Thin L (y/r) ∨ Thin L (y/s) := by
  obtain ⟨i₁,i₂,_,i₃,i₄,m,k⟩ := parts p (Nat.mul_pos (Nat.mul_pos u.pos v.pos) w.pos) h d e f i b c g j
  rcases share u v w (clear p h) m (k.trans_lt i₃) (k.trans_lt i₄) with z|z|z
  · exact .inl ((SigmaTiny.split u i₁ z m k i₂).resolve_left c)
  · exact .inr (.inl ((SigmaTiny.split v i₁ z m k i₂).resolve_left c))
  exact .inr (.inr ((SigmaTiny.split w i₁ z m k i₂).resolve_left c))

theorem two (p : a.Prime) (u : q.Prime) (v : r.Prime)
    (h : x*(y*z*t)^2=(a:ℚ)*((q*r:ℕ):ℚ)^2)
    (d : x.den≤ K) (e : y.den≤ K) (f : z.den≤ K) (i : t.den≤ K) (b : K^4≤ L)
    (c : ¬Thin L y) (g : ¬Thin L z) (j : ¬Thin L t) : False := by
  obtain ⟨_,_,i₁,i₂,i₃,m,k⟩ := parts p (Nat.mul_pos u.pos v.pos) h d e f i b c g j
  have y₀ := reserved u v (clear p h) m (k.trans_lt i₂) (k.trans_lt i₃)
  exact i₁.not_ge ((Nat.le_of_dvd m y₀).trans k)

#print axioms clear
#print axioms exclude
#print axioms reserved
#print axioms share
#print axioms parts
#print axioms three
#print axioms two

end
end SigmaShale

