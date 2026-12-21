import SigmaKestrelPaper

/-! Two-sided prime visits at nearby times and heights on a superquintic unitary orbit. -/

/-! A prime in the 7 class occurs with exponent at least four. -/

namespace SigmaOsprey
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open SigmaKestrel.Normal (prime_residue no_three normal_form even_step_square)
open SigmaKestrel (prime_sigma gain_of_dvd)
open ArithmeticFunction hiding log

def Admits (n : ℕ) : Prop :=
  ∀ a b : ℕ, n = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ)

lemma fourth {n p : ℕ} (nz : n ≠ 0) (a : Admits n) (b : Admits (σ 1 n-1))
    (pr : p.Prime) (r : p%12=7) (d : p∣n) : p^4∣n := by
  have even : Even (n.factorization p) :=
    Nat.not_odd_iff_even.mp fun o => by have := prime_residue nz a pr o; omega
  have lo := (pr.dvd_iff_one_le_factorization nz).mp d
  apply (pr.pow_dvd_iff_le_factorization nz).mpr
  by_contra! lt
  have e : n.factorization p=2 := by obtain ⟨k,hk⟩ := even; omega
  have v : 3∣σ 1 (p^2) := by
    rw [sigma_one_apply_prime_pow pr,← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    have h : (p:ZMod 3)=1 := by rw [←ZMod.natCast_mod p 3,show p%3=1 by omega]; rfl
    simp [h]
    decide
  have s := Nat.ordProj_mul_ordCompl_eq_self n p
  have c := (Nat.coprime_ordCompl pr nz).pow_left (n.factorization p)
  apply no_three nz b
  conv_rhs => rw [←s,isMultiplicative_sigma.map_mul_of_coprime c,e]
  exact dvd_mul_of_dvd_left v _

lemma forces_three {a p : ℕ} (pa : a.Prime) (pp : p.Prime)
    (ar : a%12=1) (pr : p%12=7) : 3 ∣ σ 1 (a * (p^2)^2) - 1 := by
  have cp := (Nat.coprime_primes pa pp).mpr (by omega)
  have m : σ 1 (a*(p^2)^2) % 3 = 1 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ((cp.pow_right 2).pow_right 2),
      prime_sigma pa, ←pow_mul, sigma_one_apply_prime_pow pp]
    apply (ZMod.natCast_eq_natCast_iff _ 1 3).mp
    have x : (p:ZMod 3)=1 := by rw [←ZMod.natCast_mod p 3,show p%3=1 by omega]; rfl
    have y : (a:ZMod 3)=1 := by rw [←ZMod.natCast_mod a 3,show a%3=1 by omega]; rfl
    simp [sum_range_succ,x,y]
    decide
  omega

end
end SigmaOsprey

/-! A fourth power from the 7 class has a companion divisor or a successor divisible by two or three. -/

namespace SigmaOsprey
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open SigmaKestrel.Normal (prime_residue no_three normal_form even_step_square)
open SigmaKestrel (prime_sigma gain_of_dvd)
open ArithmeticFunction hiding log

lemma partner_size {a e v p : ℕ} (ag : 1<a) (ep : 0<e) (vp : 0<v)
    (nonsimple : e≥3 ∨ v>1) :
    ∃ q : ℕ, 1<q ∧ q∣a^e*(p^2*v)^2 ∧ q^3*p^4 ≤ a^e*(p^2*v)^2 := by
  have ad : a ∣ a^e*(p^2*v)^2 := dvd_mul_of_dvd_left (dvd_pow_self a ep.ne') _
  have eq : a^e*(p^2*v)^2 = (a^e*v^2)*p^4 := by ring
  rcases nonsimple with h|h
  · refine ⟨a,ag,ad,?_⟩
    rw [eq]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by omega) h).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  rcases le_total a v with l|l
  · refine ⟨a,ag,ad,?_⟩
    rw [eq,show a^3=a*a^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_self_pow ep.ne' _) (Nat.pow_le_pow_left l _))
  have vv : v∣a^e*(p^2*v)^2 := dvd_mul_of_dvd_right
    ((dvd_mul_left v (p^2)).trans (dvd_pow_self _ (by decide))) _
  refine ⟨v,h,vv,?_⟩
  rw [eq,show v^3=v*v^2 by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (l.trans (Nat.le_self_pow ep.ne' _)))

theorem seventh_partner {n p : ℕ} (nz : n≠0) (a : Admits n) (b : Admits (σ 1 n-1))
    (pr : p.Prime) (r : p%12=7) (dv : p∣n) :
    (∃ q : ℕ, 1<q ∧ q∣n ∧ q^3*p^4≤n) ∨ 2∣σ 1 n-1 ∨ 3∣σ 1 n-1 := by
  by_cases sqn : IsSquare n
  · obtain ⟨u,h⟩ := sqn
    rw [←sq] at h
    have up : 0<u := Nat.pos_of_ne_zero (by intro e; simp [e] at h; omega)
    exact Or.inr (Or.inl (by rw [h]; exact even_iff_two_dvd.mp (even_step_square up)))
  obtain ⟨s,e,u,ps,sr,er,_,eq,_,oe⟩ := normal_form nz a b sqn
  have cp := (Nat.coprime_primes pr ps).mpr (by omega)
  have f := fourth nz a b pr r dv
  rw [eq] at f
  have h : p^4∣u^2 := ((cp.pow_right e).pow_left 4).dvd_of_dvd_mul_left f
  have up : 0<u := Nat.pos_of_ne_zero (by intro o; simp [o] at eq; omega)
  have v : p^2∣u := by
    have l := (pr.pow_dvd_iff_le_factorization (by positivity : u^2≠0)).mp h
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at l
    exact (pr.pow_dvd_iff_le_factorization up.ne').mpr (by omega)
  obtain ⟨v,hv⟩ := v
  rw [hv] at eq
  have vp : 0<v := Nat.pos_of_ne_zero (by intro o; simp [o] at hv; omega)
  by_cases simple : e=1 ∧ v=1
  · rw [simple.1,simple.2,pow_one,mul_one] at eq
    exact Or.inr (Or.inr (by rw [eq]; exact forces_three ps pr sr r))
  left
  rw [eq]
  exact partner_size ps.one_lt oe.pos vp (by omega)

end
end SigmaOsprey

/-! Pay for a prime of the 7 class above the seventh root with two cube-root increments. -/

namespace SigmaOsprey
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open Real
open SigmaKestrel (charges gain_of_dvd)

def z (n : ℕ) := (n:ℝ)^((1:ℝ)/3)

lemma zcube (n : ℕ) : z n ^ 3 = n := by
  unfold z
  rw [←Real.rpow_mul_natCast (by positivity),show (1:ℝ)/3*↑(3:ℕ)=1 by norm_num,Real.rpow_one]

lemma zpos {n : ℕ} (hn : 0<n) : 0 < z n := by unfold z; positivity
lemma zmono : Monotone z := fun i j le => by
  apply le_of_pow_le_pow_left₀ (by decide : 3≠0) (show 0≤z j by unfold z; positivity)
  rw [zcube,zcube]
  exact_mod_cast le

lemma zratio {x y q p : ℕ} (h : q^3*y ≤ p^3*x) : (q:ℝ)*z y ≤ p*z x := by
  apply le_of_pow_le_pow_left₀ (by decide : 3≠0) (show 0≤(p:ℝ)*z x by unfold z; positivity)
  rw [mul_pow,mul_pow,zcube,zcube]
  exact_mod_cast h

lemma z_gain {x y q : ℕ} (gt : 1<x) (xy : x<y) (st : y+1=σ 1 x)
    (qg : 1<q) (dvd : q∣x) :
    z x ≤ 7*q*(z y-z x) := by
  have jump : x≤q*(y-x) := gain_of_dvd gt xy st qg dvd
  have h : (7*q+1)^3 ≤ (7*q)^3 + 343*q^2 := by
    nlinarith [show 1≤q by omega]
  have v : (7*q+1)^3*x ≤ (7*q)^3*y := by
    apply (Nat.mul_le_mul_right x h).trans
    rw [add_mul]
    rw [Nat.mul_sub_left_distrib] at jump
    have j : x+q*x≤q*y := by omega
    nlinarith only [Nat.mul_le_mul_left (343*q^2) j]
  have l := zratio v
  push_cast at l
  linarith

lemma weighted_z {p N n m : ℕ} (pr : p.Prime)
    (h : z N ≤ 21*p*(z m-z n)) : ((p:ℝ)-1)⁻¹*z N ≤ 42*(z m-z n) := by
  have pp : 0<(p:ℝ) := by exact_mod_cast pr.pos
  have b := mul_le_mul (charges pr).2 h (show 0≤z N by unfold z; positivity) (by positivity)
  apply b.trans
  exact le_of_eq (by field_simp; ring)

end
end SigmaOsprey

/-! Each row loses at most one term. Its weighted loss has a two-step bound. -/

namespace SigmaOsprey
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

def lost (x X : ℕ) := x.primeFactors.filter fun p => p%12=7 ∧ X < p^7

lemma mem_lost {x X p : ℕ} (h : p∈lost x X) :
    p.Prime ∧ p∣x ∧ x≠0 ∧ p%12=7 ∧ X < p^7 := by
  obtain ⟨u,v⟩ := mem_filter.mp h
  obtain ⟨pr,d,nz⟩ := Nat.mem_primeFactors.mp u
  exact ⟨pr,d,nz,v⟩

lemma lost_one {x X : ℕ} (small : x≤X) (a : Admits x) (b : Admits (σ 1 x-1)) :
    (lost x X).card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  obtain ⟨pp,pd,nz,pr,px⟩ := mem_lost hp
  obtain ⟨pq,qd,_,qr,qx⟩ := mem_lost hq
  by_contra ne
  have cp := ((Nat.coprime_primes pp pq).mpr ne).pow 4 4
  have le := Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
    (cp.mul_dvd_of_dvd_of_dvd (fourth nz a b pp pr pd) (fourth nz a b pq qr qd))
  have g : (min p q)^7≤x := by
    apply le_trans _ le
    apply (Nat.pow_le_pow_right (show 0 < min p q from lt_min pp.pos pq.pos)
      (by decide : 7 ≤ 4+4)).trans
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (min_le_left ..) _) (Nat.pow_le_pow_left (min_le_right ..) _)
  rcases le_total p q with h|h
  · rw [min_eq_left h] at g; omega
  rw [min_eq_right h] at g; omega

lemma charge_lost {x y w X p : ℕ} (gt : 1<x) (xy : x<y) (yw : y<w)
    (st : y+1=σ 1 x) (st' : w+1=σ 1 y)
    (a : Admits x) (b : Admits y) (hp : p∈lost x X) :
    ((p:ℝ)-1)⁻¹*z X ≤ 42*(z w-z x) := by
  obtain ⟨pp,pd,nz,pr,px⟩ := mem_lost hp
  have bn : Admits (σ 1 x-1) := by rw [←st,Nat.add_sub_cancel]; exact b
  have xm := zmono xy.le
  have ym := zmono yw.le
  apply weighted_z pp
  rcases seventh_partner nz a bn pp pr pd with ⟨q,qg,dq,u⟩|small
  · have l : q^3*X ≤ p^3*x := by
      apply (Nat.mul_le_mul_left _ px.le).trans
      rw [show q^3*p^7 = p^3*(q^3*p^4) by ring]
      exact Nat.mul_le_mul_left _ u
    have r := zratio l
    have g := z_gain gt xy st qg dq
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<q by positivity)
    apply r.trans
    apply (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg p)).trans
    have c : 7*(z y-z x) ≤ 21*(z w-z x) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left c (show 0≤(p:ℝ)*q by positivity)]
  rw [←st,Nat.add_sub_cancel] at small
  have d : p^4 ≤ x := Nat.le_of_dvd (by omega) (fourth nz a bn pp pr pd)
  have l := zratio (q:=1) (x:=x) (p:=p) (y:=X) (by
    rw [one_pow,one_mul]
    apply px.le.trans
    rw [show p^7=p^3*p^4 by ring]
    exact Nat.mul_le_mul_left _ d)
  norm_num at l
  have v : z x ≤ 21*(z w-z x) := by
    rcases small with h|h
    · have u := z_gain (gt.trans xy) yw st' (by decide : 1<2) h
      push_cast at u
      linarith
    have u := z_gain (gt.trans xy) yw st' (by decide : 1<3) h
    push_cast at u
    linarith
  apply l.trans
  nlinarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) p)]

end
end SigmaOsprey

/-! A uniform bound on all 7-class charges above the seventh root of the endpoint. -/

namespace SigmaOsprey
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

structure Path (x : ℕ → ℕ) : Prop where
  mono : StrictMono x
  pos : ∀ i, 1<x i
  step : ∀ i, x (i+1)+1=σ 1 (x i)
  ok : ∀ i, Admits (x i)

def loss (n X : ℕ) := ∑ p ∈ lost n X, ((p:ℝ)-1)⁻¹

namespace Path
variable {x : ℕ → ℕ} (h : Path x)
include h

lemma next_ok (i : ℕ) : Admits (σ 1 (x i)-1) := by
  rw [←h.step,Nat.add_sub_cancel]
  exact h.ok _

lemma single {i N : ℕ} (hi : i≤N) {b : ℝ} (bn : 0≤b)
    (f : ∀ p ∈ lost (x i) (x N), ((p:ℝ)-1)⁻¹≤b) :
    loss (x i) (x N) ≤ b := by
  apply (sum_le_sum f).trans
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_of_le_one_left bn
  exact_mod_cast lost_one (h.mono.monotone hi) (h.ok i) (h.next_ok i)

lemma two {i N : ℕ} (hi : i≤N) :
    loss (x i) (x N) * z (x N) ≤ 42*(z (x (i+2))-z (x i)) := by
  have zp := zpos (Nat.zero_lt_of_lt (h.pos N))
  rw [←le_div_iff₀ zp]
  have lo := zmono (h.mono.monotone (show i ≤ i+2 by omega))
  apply h.single hi (by positivity [sub_nonneg.mpr lo])
  intro p hp
  rw [le_div_iff₀ zp]
  exact charge_lost (h.pos i) (h.mono (Nat.lt_succ_self _)) (h.mono (Nat.lt_succ_self _))
    (h.step i) (h.step (i+1)) (h.ok i) (h.ok (i+1)) hp

theorem loss_sum (N : ℕ) : ∑ i ∈ range N, loss (x i) (x N) ≤ 85 := by
  cases N with
  | zero => simp
  | succ N =>
    have last : loss (x N) (x (N+1)) ≤ 1 := by
      apply h.single (Nat.le_succ _) (by norm_num)
      intro p hp
      have pr := (mem_lost hp).1
      have l : (2:ℝ) ≤ p := by exact_mod_cast pr.two_le
      exact (inv_le_one₀ (by linarith)).mpr (by linarith)
    rw [sum_range_succ]
    suffices b : ∑ i ∈ range N, loss (x i) (x (N+1)) ≤ 84 by linarith
    let F (i : ℕ) := z (x (i+1))+z (x i)
    have u : ∀ i∈range N, loss (x i) (x (N+1))*z (x (N+1)) ≤ 42*(F (i+1)-F i) := by
      intro i hi
      have e : F (i+1)-F i = z (x (i+2))-z (x i) := by unfold F; ring
      rw [e]
      exact h.two ((mem_range.mp hi).le.trans (Nat.le_succ N))
    have r := sum_le_sum u
    rw [←sum_mul,←mul_sum,sum_range_sub] at r
    apply le_of_mul_le_mul_right _ (zpos (Nat.zero_lt_of_lt (h.pos (N+1))))
    apply r.trans
    have a := zpos (Nat.zero_lt_of_lt (h.pos 0))
    have b := zpos (Nat.zero_lt_of_lt (h.pos 1))
    have c := zmono (h.mono.monotone (Nat.le_succ N))
    dsimp only [F]
    linarith
end Path

end
end SigmaOsprey

#print axioms SigmaOsprey.fourth
#print axioms SigmaOsprey.seventh_partner
#print axioms SigmaOsprey.weighted_z
#print axioms SigmaOsprey.charge_lost
#print axioms SigmaOsprey.Path.loss_sum

/-! The three real characters needed to isolate 7 modulo 12, with their bounded partial sums. -/

namespace SigmaOsprey
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

namespace Arc

def tab (j : Fin 3) (n : ℕ) : ℤ :=
  if j=0 then (if n%3=1 then 1 else if n%3=2 then -1 else 0)
  else if j=1 then (if n%4=1 then 1 else if n%4=3 then -1 else 0)
  else if n=1 ∨ n=11 then 1 else if n=5 ∨ n=7 then -1 else 0

def pref (j : Fin 3) (n : ℕ) : ℤ :=
  if j=0 then (if n%3=1 then 1 else 0)
  else if j=1 then (if n%4=1 ∨ n%4=2 then 1 else 0)
  else if 1≤n ∧ n≤4 then 1 else if 7≤n ∧ n≤10 then -1 else 0

def ch (j : Fin 3) (n : ℕ) : ℝ := tab j (n%12)
def A (j : Fin 3) (n : ℕ) : ℝ := pref j (n%12)
def H (j : Fin 3) (n : ℕ) := ∑ k ∈ Icc 1 n, ch j k / k

lemma table_mul : ∀ j : Fin 3, ∀ a b : Fin 12,
    tab j (a.val*b.val%12) = tab j a.val * tab j b.val := by decide

lemma ch_mul (j : Fin 3) (m n : ℕ) : ch j (m*n) = ch j m * ch j n := by
  unfold ch
  rw [Nat.mul_mod]
  exact_mod_cast table_mul j ⟨_,Nat.mod_lt m (by decide)⟩ ⟨_,Nat.mod_lt n (by decide)⟩

lemma ch_abs (j : Fin 3) (n : ℕ) : |ch j n| ≤ 1 := by
  have t : ∀ k : Fin 3, ∀ a : Fin 12, |tab k a.val|≤1 := by decide
  unfold ch
  exact_mod_cast t j ⟨_,Nat.mod_lt n (by decide)⟩

lemma A_abs (j : Fin 3) (n : ℕ) : |A j n| ≤ 1 := by
  have t : ∀ k : Fin 3, ∀ a : Fin 12, |pref k a.val|≤1 := by decide
  unfold A
  exact_mod_cast t j ⟨_,Nat.mod_lt n (by decide)⟩

lemma A_succ (j : Fin 3) (n : ℕ) : A j (n+1) = A j n + ch j (n+1) := by
  have t : ∀ k : Fin 3, ∀ a : Fin 12,
      pref k ((a.val+1)%12) = pref k a.val + tab k ((a.val+1)%12) := by decide
  unfold A ch
  rw [Nat.add_mod n 1 12]
  exact_mod_cast t j ⟨_,Nat.mod_lt n (by decide)⟩

lemma H_succ (j : Fin 3) (n : ℕ) :
    H j (n+1) = H j n + ch j (n+1)/((n:ℝ)+1) := by
  unfold H
  rw [sum_Icc_succ_top (by omega)]
  push_cast
  rfl

end Arc

end
end SigmaOsprey

/-! Explicit harmonic character bounds by summation by parts. -/

namespace SigmaOsprey
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

namespace Arc

def V (j : Fin 3) (n : ℕ) := H j n - A j n / ((n:ℝ)+1)

lemma v_diff (j : Fin 3) (n : ℕ) :
    |V j (n+1)-V j n| ≤ 1/((n:ℝ)+1) - 1/((n:ℝ)+2) := by
  have g : V j (n+1)-V j n = A j (n+1) * (1/((n:ℝ)+1) - 1/((n:ℝ)+2)) := by
    unfold V
    rw [H_succ,A_succ,Nat.cast_add_one]
    ring
  have l : 0 ≤ 1/((n:ℝ)+1) - 1/((n:ℝ)+2) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [g,abs_mul,abs_of_nonneg l]
  exact mul_le_of_le_one_left l (A_abs j _)

lemma v_tail (j : Fin 3) {i n : ℕ} (h : i≤n) :
    |V j n - V j i| ≤ 1/((i:ℝ)+1)-1/((n:ℝ)+1) := by
  induction n,h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    apply (abs_sub_le (V j (n+1)) (V j n) (V j i)).trans
    rw [Nat.cast_add_one,show (n:ℝ)+1+1=n+2 by ring]
    linarith only [v_diff j n,ih]

lemma harmonic_tail (j : Fin 3) {i n : ℕ} (h : i≤n) :
    |H j n-H j i| ≤ 2/((i:ℝ)+1) := by
  have de (m : ℕ) : |H j m - V j m| ≤ 1/((m:ℝ)+1) := by
    rw [V,sub_sub_cancel,abs_div,abs_of_pos (by positivity : (0:ℝ) < m+1)]
    exact div_le_div_of_nonneg_right (A_abs j m) (by positivity)
  have u := abs_sub_le (H j n) (V j n) (H j i)
  have v := abs_sub_le (V j n) (V j i) (H j i)
  rw [abs_sub_comm (V j i)] at v
  rw [show 2/((i:ℝ)+1)=1/((i:ℝ)+1)+1/((i:ℝ)+1) by ring]
  linarith only [de i,de n,v_tail j h,u,v]

lemma harmonic_lower (j : Fin 3) {n : ℕ} (h : 1≤n) : 1/6 ≤ H j n := by
  by_cases lo : n<2
  · have e : n=1 := by omega
    subst n
    fin_cases j <;> norm_num [H,ch,tab]
  have b : 1/2 ≤ V j 2 := by
    fin_cases j <;> norm_num [V,H_succ,H,ch,A,pref,tab,show Icc 1 2 = ({1,2} : Finset ℕ) by decide]
  have d := (abs_le.mp (v_tail j (le_of_not_gt lo))).1
  have r := (abs_le.mp (A_abs j n)).1
  have w := div_le_div_of_nonneg_right r (by positivity : 0≤(n:ℝ)+1)
  unfold V at b d
  push_cast at b d
  norm_num only [neg_div,show (2:ℝ)+1=3 by norm_num] at b d w
  linarith only [b,d,w]

end Arc

end
end SigmaOsprey

/-! The character-weighted sum of log n / n is uniformly bounded. -/

namespace SigmaOsprey
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

namespace Arc
open Real

def incr (n : ℕ) := log ((n:ℝ)+1)-log n

lemma integral_log (n : ℕ) : ∑ i ∈ Icc 1 n, incr i = log ((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),ih,incr,Nat.cast_add_one]
    ring

lemma log_id (j : Fin 3) (n : ℕ) :
    ∑ i∈Icc 1 n, ch j i / i * log i =
      H j n*log ((n:ℝ)+1) - ∑ i∈Icc 1 n, H j i*incr i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),ih,incr,H_succ,Nat.cast_add_one]
    ring

lemma incr_bound {i : ℕ} (ip : 0 < i) :
    0 ≤ incr i ∧ incr i ≤ 1/(i:ℝ) := by
  have p : (0:ℝ) < i := by exact_mod_cast ip
  unfold incr
  refine ⟨sub_nonneg.mpr (log_le_log p (by linarith)),?_⟩
  rw [←log_div (by positivity) p.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

lemma reciprocal_sum (n : ℕ) :
    ∑ i∈Icc 1 n, 2*(1/(i:ℝ)-1/((i:ℝ)+1)) = 2*(1-1/((n:ℝ)+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),ih,Nat.cast_add_one]
    ring

theorem log_bound (j : Fin 3) (n : ℕ) :
    |∑ i∈Icc 1 n, ch j i / i * log i| ≤ 2 := by
  rw [log_id,←integral_log,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (sum_le_sum (g:=fun i : ℕ => 2*(1/(i:ℝ)-1/((i:ℝ)+1))) ?_)
  · rw [reciprocal_sum]
    linarith [show 0 ≤ 1/((n:ℝ)+1) by positivity]
  intro i hi
  obtain ⟨ip,il⟩ := mem_Icc.mp hi
  have gt : 0 < i := ip
  obtain ⟨a,b⟩ := incr_bound gt
  rw [←sub_mul,abs_mul,abs_of_nonneg a]
  apply (mul_le_mul (harmonic_tail j il) b a (by positivity)).trans
  have : (0:ℝ) < i := by exact_mod_cast gt
  exact le_of_eq (by field_simp; ring)

end Arc

end
end SigmaOsprey

/-! A finite weighted von Mangoldt identity, via a change of variables among multiples. -/

namespace SigmaOsprey
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

namespace Arc
open Real
open scoped ArithmeticFunction.vonMangoldt

lemma multiples (f : ℕ → ℝ) {d N : ℕ} (dp : 0<d) :
    ∑ m∈Icc 1 (N/d), f (m*d) = ∑ n∈Icc 1 N with d∣n, f n := by
  apply sum_bij (fun m _ => m*d)
  · intro m hm
    obtain ⟨mp,le⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos mp dp,(Nat.le_div_iff_mul_le dp).mp le⟩,
      dvd_mul_left _ _⟩
  · intro m _ n _ eq
    exact Nat.eq_of_mul_eq_mul_right dp eq
  · intro n hn
    obtain ⟨hn,dv⟩ := mem_filter.mp hn
    obtain ⟨np,le⟩ := mem_Icc.mp hn
    have e := Nat.div_mul_cancel dv
    have pt : 0<n/d := by
      by_contra! bad
      rw [Nat.eq_zero_of_le_zero bad,zero_mul] at e
      omega
    exact ⟨n/d,mem_Icc.mpr ⟨pt,(Nat.le_div_iff_mul_le dp).mpr (e.le.trans le)⟩,e⟩
  · intro _ _; rfl

theorem convolution (f : ℕ → ℝ) (N : ℕ) :
    ∑ n∈Icc 1 N, f n * log n = ∑ d∈Icc 1 N, Λ d * ∑ m∈Icc 1 (N/d), f (m*d) := by
  have row (n : ℕ) (hn : n∈Icc 1 N) :
      f n*log n = ∑ d∈Icc 1 N, if d∣n then Λ d * f n else 0 := by
    obtain ⟨np,nl⟩ := mem_Icc.mp hn
    have v : (Icc 1 N).filter (·∣n) = n.divisors := by
      ext d
      rw [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 np,(Nat.le_of_dvd np h.1).trans nl⟩,h.1⟩⟩
    rw [←sum_filter,v,←sum_mul,ArithmeticFunction.vonMangoldt_sum,mul_comm]
  rw [sum_congr rfl row,sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [←sum_filter,←mul_sum,multiples f (mem_Icc.mp hd).1]

lemma psi_bound (N : ℕ) :
    ∑ d∈Icc 1 N, Λ d ≤ (log 4+4)*N := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at h
  apply le_trans _ h
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) le_rfl)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

end Arc

end
end SigmaOsprey

/-! A uniform elementary bound for the three character twists of the von Mangoldt sum. -/

namespace SigmaOsprey
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

namespace Arc
open Real
open scoped ArithmeticFunction.vonMangoldt

def tw (j : Fin 3) (d : ℕ) := Λ d * (ch j d / d)
def T (j : Fin 3) (N : ℕ) := ∑ d∈Icc 1 N, tw j d

lemma convolution_tw (j : Fin 3) (N : ℕ) :
    |∑ d∈Icc 1 N, tw j d * H j (N/d)| ≤ 2 := by
  apply le_trans _ (log_bound j N)
  rw [convolution (fun n => ch j n / n)]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro d _
  rw [tw,mul_assoc,H,mul_sum]
  congr 1
  apply sum_congr rfl
  intro m _
  rw [ch_mul,Nat.cast_mul]
  ring

lemma round_tw {N d : ℕ} (dp : 1≤d) :
    (N:ℝ) * (1/(d:ℝ)) * (2 / (((N/d:ℕ):ℝ)+1)) ≤ 2 := by
  have pd : (0:ℝ)<d := by exact_mod_cast (show 0<d from dp)
  have v : (N:ℝ) ≤ d*(((N/d:ℕ):ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ N dp).le
  field_simp
  linarith

lemma round_error (j : Fin 3) {N d : ℕ} (dp : 1≤d) :
    (N:ℝ)*|tw j d * H j N - tw j d * H j (N/d)| ≤ Λ d * 2 := by
  have non : 0≤Λ d := ArithmeticFunction.vonMangoldt_nonneg
  rw [←mul_sub,tw,abs_mul,abs_mul,abs_of_nonneg non,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
  have u := harmonic_tail j (Nat.div_le_self N d)
  have l := div_le_div_of_nonneg_right (ch_abs j d) (Nat.cast_nonneg (α:=ℝ) d)
  apply le_trans _ (mul_le_mul_of_nonneg_left (round_tw (N:=N) dp) non)
  calc
    _ ≤ (N:ℝ) * (Λ d * (1 / d) * (2 / (((N/d:ℕ):ℝ)+1))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left l non) u (abs_nonneg _) (by positivity))
        (Nat.cast_nonneg N)
    _ = _ := by ring

theorem twist (j : Fin 3) {N : ℕ} (np : 1≤N) :
    |T j N| ≤ 12*(log 4+5) := by
  have err : |T j N * H j N - ∑ d∈Icc 1 N, tw j d * H j (N/d)| ≤ (log 4+4)*2 := by
    rw [T,sum_mul,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0<N from np) : 0<(N:ℝ))
    rw [mul_sum]
    apply (sum_le_sum (fun d hd => round_error j (N:=N) (mem_Icc.mp hd).1)).trans
    rw [←sum_mul]
    linarith only [psi_bound N]
  have h := harmonic_lower j np
  have l := abs_sub_abs_le_abs_sub (T j N*H j N) (∑ d∈Icc 1 N, tw j d * H j (N/d))
  rw [abs_mul,abs_of_pos (by linarith : 0 < H j N)] at l
  nlinarith only [l,err,convolution_tw j N,mul_le_mul_of_nonneg_left h (abs_nonneg (T j N))]

end Arc

end
end SigmaOsprey

/-! The elementary upper estimate for the untwisted sum. -/

namespace SigmaOsprey
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

namespace Arc
open Real
open scoped ArithmeticFunction.vonMangoldt

def W (N : ℕ) := ∑ d∈Icc 1 N, Λ d / d

lemma total {N : ℕ} (np : 1≤N) : W N ≤ log N + (log 4+4) := by
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N from np)
  have floorSum : ∑ d∈Icc 1 N, Λ d * (↑(N/d:ℕ):ℝ) ≤ N*log N := by
    have id := convolution (fun _ => 1) N
    simp only [one_mul,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at id
    rw [←id]
    apply le_trans (sum_le_sum (g:=fun _ => log N) ?_)
    · simp
    intro i hi
    obtain ⟨ip,ile⟩ := mem_Icc.mp hi
    apply log_le_log (by exact_mod_cast (show 0 < i from ip))
    exact_mod_cast ile
  have h (d : ℕ) (hd : d∈Icc 1 N) :
      (N:ℝ)*(Λ d /d) - Λ d ≤ Λ d * (↑(N/d:ℕ):ℝ) := by
    have dp : 0<d := (mem_Icc.mp hd).1
    have r : (N:ℝ)/d-1 ≤ (↑(N/d:ℕ):ℝ) := by
      simpa only [Nat.floor_div_natCast,Nat.floor_natCast] using
        (Nat.sub_one_lt_floor ((N:ℝ)/d)).le
    apply le_trans _ (mul_le_mul_of_nonneg_left r ArithmeticFunction.vonMangoldt_nonneg)
    exact le_of_eq (by ring)
  have u := sum_le_sum h
  rw [sum_sub_distrib,←mul_sum] at u
  apply le_of_mul_le_mul_left _ hN
  unfold W
  linarith only [u,psi_bound N,floorSum]

end Arc

end
end SigmaOsprey

/-! Majorants for the primes in the 7 class and for the complement, using the three twists. -/

namespace SigmaOsprey
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

namespace Arc
open Real
open scoped ArithmeticFunction.vonMangoldt

def flag (n : ℕ) := (1 + ch 0 n - ch 1 n - ch 2 n)/4
def yes (n : ℕ) := flag n * (Λ n / n)
def no (n : ℕ) := (1-flag n) * (Λ n / n)

lemma flag_bounds (n : ℕ) : 0≤flag n ∧ flag n≤1 := by
  have t : ∀ i : Fin 12,
      0 ≤ 1+tab 0 i.val-tab 1 i.val-tab 2 i.val ∧
        1+tab 0 i.val-tab 1 i.val-tab 2 i.val ≤ 4 := by decide
  let m := n%12
  have h : (0:ℝ) ≤ 1+ch 0 n-ch 1 n-ch 2 n ∧
      1+ch 0 n-ch 1 n-ch 2 n≤4 := by
    unfold ch
    exact_mod_cast t ⟨m,Nat.mod_lt n (by decide)⟩
  unfold flag
  constructor <;> linarith

lemma flag_yes {p : ℕ} (rp : p%12=7) : flag p=1 := by
  norm_num [flag,ch,rp,tab,show (2:Fin 3)≠0 by decide]

lemma flag_no {p : ℕ} (pp : p.Prime) (three : p≠3) (rp : p%12≠7) : flag p=0 := by
  have r : p%12=1 ∨ p%12=2 ∨ p%12=5 ∨ p%12=11 := by
    have nt : ¬3∣p := fun d => three ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d).symm
    have o := pp.eq_two_or_odd
    omega
  rcases r with r|r|r|r <;> norm_num [flag,ch,r,tab,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]

lemma yes_nonneg (n : ℕ) : 0≤yes n := mul_nonneg (flag_bounds _).1
  (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))

lemma no_nonneg (n : ℕ) : 0≤no n := mul_nonneg (sub_nonneg.mpr (flag_bounds _).2)
  (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))

lemma yes_sum (N : ℕ) :
    4 * ∑ n∈Icc 1 N, yes n = W N + T 0 N - T 1 N - T 2 N := by
  unfold W T
  rw [mul_sum, ←sum_add_distrib,←sum_sub_distrib,←sum_sub_distrib]
  exact sum_congr rfl fun n _ => by unfold yes flag tw; ring

lemma no_sum (N : ℕ) :
    4 * ∑ n∈Icc 1 N, no n = 3*W N - T 0 N + T 1 N + T 2 N := by
  unfold W T
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl fun n _ => by unfold no flag tw; ring

def residueC : ℝ := 10*(log 4+5)

theorem sums {N : ℕ} (np : 1≤N) :
    (∑ n∈Icc 1 N, yes n) ≤ (1/4:ℝ)*log N+residueC ∧
    (∑ n∈Icc 1 N, no n) ≤ (3/4:ℝ)*log N+residueC := by
  have h0 := abs_le.mp (twist 0 np)
  have h1 := abs_le.mp (twist 1 np)
  have h2 := abs_le.mp (twist 2 np)
  have ht := total np
  have lg : 0≤log 4 := by positivity
  unfold residueC
  constructor
  · linarith [yes_sum N]
  · linarith [no_sum N]

end Arc

end
end SigmaOsprey

/-! The surviving primes are charged to the complement and the 7 class at different cutoffs. -/

namespace SigmaOsprey
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open Real
open SigmaKestrel (layer)

def kept (N X : ℕ) := (Nat.primesLE N).filter fun p => p%12≠7 ∨ p^7≤X
def w (p : ℕ) := ((p:ℝ)-1)⁻¹

namespace Arc
open scoped ArithmeticFunction.vonMangoldt

lemma kept_point {N X p : ℕ} (hp : p∈kept N X) :
    log p / p ≤ no p + (if p≤Nat.nthRoot 7 X then yes p else 0) +
        (if p=3 then log 3 / 3 else 0) := by
  obtain ⟨m,h⟩ := mem_filter.mp hp
  have pr := (Nat.mem_primesLE.mp m).2
  have nn := no_nonneg p
  have yn := yes_nonneg p
  by_cases p3 : p=3
  · rw [ite_eq_left p3,p3]
    push_cast
    subst p
    split <;> linarith
  rw [ite_eq_right p3,add_zero]
  by_cases y : p≤Nat.nthRoot 7 X
  · rw [ite_eq_left y,no,yes,ArithmeticFunction.vonMangoldt_apply_prime pr]
    exact le_of_eq (by ring)
  have ne := h.resolve_right fun l => y ((Nat.le_nthRoot_iff (by decide : 7≠0)).mpr l)
  rw [ite_eq_right y,no,flag_no pr p3 ne,ArithmeticFunction.vonMangoldt_apply_prime pr]
  simp

lemma elementary_cap {N X : ℕ} (np : 0<N) (xp : 0<X) :
    (∑ p ∈ kept N X, log p / p) ≤ 3/4*log N+1/28*log X+2*residueC+log 3/3 := by
  let Y := Nat.nthRoot 7 X
  have yp : 1≤Y := (Nat.le_nthRoot_iff (by decide : 7≠0)).mpr (by rw [one_pow]; exact xp)
  have ys : Y^7≤X := (Nat.le_nthRoot_iff (by decide : 7≠0)).mp (le_refl Y)
  have ly := log_le_log (show 0<(Y:ℝ)^7 by positivity)
    (show (Y:ℝ)^7≤X by exact_mod_cast ys)
  rw [log_pow] at ly
  push_cast at ly
  have sub : kept N X ⊆ Icc 1 N := fun p hp => by
    obtain ⟨l,q⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨q.one_le,l⟩
  have a := sum_le_sum (fun p (hp : p ∈ kept N X) => kept_point hp)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,sum_ite_eq'] at a
  have sn : ∑ p∈kept N X, no p ≤ 3/4*log N+residueC :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => no_nonneg _)).trans (sums np).2
  have sb : (kept N X).filter (·≤Y) ⊆ Icc 1 Y := fun p hp =>
    mem_Icc.mpr ⟨(mem_Icc.mp (sub (mem_filter.mp hp).1)).1,(mem_filter.mp hp).2⟩
  have sy : ∑ p∈kept N X with p≤Y, yes p ≤ 1/4*log Y+residueC :=
    (sum_le_sum_of_subset_of_nonneg sb (fun _ _ _ => yes_nonneg _)).trans (sums yp).1
  have e : (if 3∈kept N X then log 3/3 else 0) ≤ log 3/3 := by split <;> first | exact le_rfl | positivity
  dsimp only [Y] at sy ly
  linarith only [a,sn,sy,ly,e]

end Arc

end
end SigmaOsprey

/-! A uniform mass bound with the actual visit weight. -/

namespace SigmaOsprey
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open Real
open SigmaKestrel (layer)

lemma wpos {p : ℕ} (pr : p.Prime) : 0<w p :=
  inv_pos.mpr (sub_pos.mpr (by exact_mod_cast pr.one_lt))

lemma correction (k : ℕ) :
    (∑ p ∈ Nat.primesLE (2^k), log p/(p*((p:ℝ)-1))) ≤ 4*log 4 := by
  have sum (j : ℕ) :
      (∑ p ∈ Nat.primesLE (2^j), (log p/(p*((p:ℝ)-1)))) ≤ 2*log 4*∑ i ∈ range j, (1/2:ℝ)^i := by
    induction j with
    | zero =>
      have e : Nat.primesLE 1=∅ := by decide
      simp [e]
    | succ j ih => have b := layer j; rw [sum_range_succ]; linarith
  have b := (sum k).trans (mul_le_mul_of_nonneg_left (sum_geometric_two_le k) (show 0≤2*log 4 by positivity))
  linarith only [b]

def fixed : ℝ := 2*Arc.residueC+log 3/3+4*log 4

theorem mass {N X : ℕ} (np : 0<N) (xp : 0<X) :
    (∑ p ∈ kept N X, log p * w p) ≤ 3/4*log N+1/28*log X+fixed := by
  have sub : kept N X ⊆ Nat.primesLE (2^N) := fun p hp => by
    obtain ⟨l,q⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨l.trans (Nat.lt_two_pow_self).le,q⟩
  have upper : (∑ p ∈ kept N X, log p/(p*((p:ℝ)-1))) ≤ 4*log 4 := by
    apply le_trans _ (correction N)
    apply sum_le_sum_of_subset_of_nonneg sub
    intro p hp _
    have h : (1:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    exact div_nonneg (log_nonneg h.le) (by positivity)
  have eq : (∑ p ∈ kept N X, log p * w p)=
      (∑ p ∈ kept N X, log p/p) + ∑ p ∈ kept N X, log p/(p*((p:ℝ)-1)) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have pr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have a : (p:ℝ)≠0 := by exact_mod_cast pr.ne_zero
    have z : (p:ℝ)-1≠0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast pr.one_lt))
    unfold w
    field_simp
    ring
  unfold fixed
  linarith only [eq,upper,Arc.elementary_cap np xp]

end
end SigmaOsprey

#print axioms SigmaOsprey.Arc.harmonic_lower
#print axioms SigmaOsprey.Arc.twist
#print axioms SigmaOsprey.Arc.total
#print axioms SigmaOsprey.Arc.sums
#print axioms SigmaOsprey.Arc.elementary_cap
#print axioms SigmaOsprey.mass

/-! The loss sum absorbs all deleted visits, including the boundary term. -/

namespace SigmaOsprey
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open Real
open SigmaKestrel (prime_sigma total_price)

def visits (x : ℕ → ℕ) (N p : ℕ) :=
  (range N).filter fun i => p ∣ x i ∧ p^5 ≤ x i

namespace Path
variable {x : ℕ → ℕ} (h : Path x)
include h

lemma np (i : ℕ) : ¬(x i).Prime := by
  intro pr
  have e := (h.step i).trans (prime_sigma pr)
  exact (h.mono (Nat.lt_succ_self i)).ne (Nat.add_right_cancel e).symm

lemma discarded (N : ℕ) :
    ∑ p ∈ Nat.primesLE N \ kept N (x N), ((visits x N p).card:ℝ)*w p ≤ 85 := by
  let S := Nat.primesLE N \ kept N (x N)
  have swap : (∑ p ∈ S, ((visits x N p).card:ℝ)*w p) =
      ∑ i ∈ range N, ∑ p ∈ S with p ∣ x i ∧ p^5 ≤ x i, w p := by
    simp only [sum_filter]
    rw [sum_comm (s:=range N)]
    apply sum_congr rfl
    intro p _
    simp only [←sum_filter,visits,sum_const,nsmul_eq_mul]
  rw [show Nat.primesLE N \ kept N (x N)=S from rfl,swap]
  apply le_trans _ (h.loss_sum N)
  apply sum_le_sum
  intro i _
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨m,o⟩ := mem_sdiff.mp a
    have no : ¬(p%12≠7 ∨ p^7≤x N) := fun yes => o (mem_filter.mpr ⟨m,yes⟩)
    push Not at no
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨(Nat.mem_primesLE.mp m).2,b.1,(Nat.zero_lt_of_lt (h.pos i)).ne'⟩,no⟩
  · intro p hp _
    exact (wpos (mem_lost hp).1).le

theorem budget {d : ℕ} (dp : 0<d)
    (lower : ∃ I : ℕ, ∀ i ≥ I, i^(5*d+1) ≤ (x i)^d) :
    ∃ C : ℝ, ∀ N : ℕ, 1<N → log (x N) ≤ C +
      (∑ p ∈ kept N (x N), ((visits x N p).card:ℝ)*w p) + log (x N)/log N := by
  obtain ⟨C,b⟩ := total_price dp h.mono h.pos h.step h.np lower
  refine ⟨C+85,?_⟩
  intro N ng
  have e : kept N (x N) ⊆ Nat.primesLE N := filter_subset _ _
  have r := sum_sdiff e (f:=fun p => ((visits x N p).card:ℝ)*w p)
  have t : log (x N) ≤ C + (∑ p ∈ Nat.primesLE N, ((visits x N p).card:ℝ)*w p) +
      log (x N)/log N := b N ng
  linarith only [r,t,h.discarded N]

end Path

end
end SigmaOsprey

#print axioms SigmaOsprey.Path.np
#print axioms SigmaOsprey.Path.discarded
#print axioms SigmaOsprey.Path.budget

/-! The weight above the square root of a cutoff is uniformly bounded. -/

namespace SigmaOsprey
noncomputable section
open Finset Filter Real
open SigmaKestrel (close)
open scoped Classical
variable {N M k r L p : ℕ} {x : ℕ → ℕ}

def weight (N : ℕ) := ∑ p ∈ N.primesLE, w p

lemma weight_sqrt (h : 4 ≤ N) : weight N ≤ weight N.sqrt + 8 := by
  have pN : 1< N := by omega
  have nn : 0< log N := log_pos (by exact_mod_cast pN)
  have sub : N.sqrt.primesLE ⊆ N.primesLE :=
    Nat.primesLE_mono (Nat.sqrt_lt_self pN).le
  let S := N.primesLE \ N.sqrt.primesLE
  have point (p : ℕ) (hp : p ∈ S) : log N * w p ≤ 4*(log p / p) := by
    obtain ⟨g,t⟩ := mem_sdiff.mp hp
    obtain ⟨_,pr⟩ := Nat.mem_primesLE.mp g
    have e : N.sqrt< p := lt_of_not_ge fun a => t (Nat.mem_primesLE.mpr ⟨a,pr⟩)
    have b := log_le_log (show 0<(N:ℝ) by positivity)
      (show (N:ℝ)≤(p:ℝ)^2 by exact_mod_cast (show N≤ p^2 by rw [sq]; exact (Nat.sqrt_lt.mp e).le))
    rw [log_pow] at b
    push_cast at b
    have w2 : w p ≤ 2*(p:ℝ)⁻¹ := (SigmaKestrel.charges pr).2
    exact (mul_le_mul b w2 (wpos pr).le (by linarith)).trans (le_of_eq (by rw [div_eq_mul_inv]; ring))
  have u := sum_le_sum point
  rw [←mul_sum,←mul_sum] at u
  have a : (∑ p ∈ S, log p / p) ≤ log N+log 4 := by
    refine le_trans ?_ (SigmaKestrel.sum_prime_log_div_le (N:=N) pN.le)
    apply sum_le_sum_of_subset_of_nonneg sdiff_subset
    intro p hp _
    have d := (Nat.mem_primesLE.mp hp).2
    exact div_nonneg (log_nonneg (by exact_mod_cast d.one_le)) (by positivity)
  have e := log_le_log (by norm_num : (0:ℝ)<4) (show (4:ℝ)≤ N by exact_mod_cast h)
  have cap : ∑ p ∈ S, w p ≤ 8 := by
    apply le_of_mul_le_mul_left _ nn
    linarith only [a,u,e]
  have s : (∑ p ∈ S, w p) + weight N.sqrt=weight N := sum_sdiff sub
  linarith only [s,cap]

lemma small_weight (h : N≤3) : weight N ≤ 4 := by
  have t : N.primesLE ⊆ range 4 := fun p hp =>
    mem_range.mpr ((Nat.mem_primesLE.mp hp).1.trans_lt (by omega))
  have b : ∀ p ∈ N.primesLE, w p ≤ 1 := by
    intro p hp
    have q : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    exact (inv_le_one₀ (by linarith : 0<(p:ℝ)-1)).mpr (by linarith)
  refine (sum_le_sum b).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card t).trans (le_of_eq (card_range _))

#print axioms weight_sqrt
#print axioms small_weight
end
end SigmaOsprey

/-! Iterating the square-root estimate bounds the total weight by a double logarithm. -/

namespace SigmaOsprey
noncomputable section
open Finset Filter Real
open SigmaKestrel (close)
open scoped Classical
variable {N M k r L p : ℕ} {x : ℕ → ℕ}

theorem weight_bound (h : 2≤ N) : weight N ≤ 20+16*log (log N) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases a : N≤3
    · have b := log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤ N by exact_mod_cast h)
      have t := log_le_log (by norm_num : (0:ℝ)<2⁻¹)
        (show (2:ℝ)⁻¹≤ log N by linarith [log_two_gt_d9])
      rw [log_inv] at t
      linarith only [small_weight a,t,log_two_lt_d9]
    have four : 4≤ N := by omega
    have m : 2≤ N.sqrt := Nat.le_sqrt.mpr four
    have ih' := ih N.sqrt (Nat.sqrt_lt_self (by omega)) m
    have u : (1:ℝ)< N.sqrt := by exact_mod_cast (show 1< N.sqrt by omega)
    have v := log_le_log (show 0<(N.sqrt:ℝ)^2 by positivity)
      (show (N.sqrt:ℝ)^2≤ N by rw [sq]; exact_mod_cast Nat.sqrt_le N)
    rw [log_pow] at v
    push_cast at v
    have t := log_le_log (show 0<2*log N.sqrt by have := log_pos u; positivity) v
    rw [log_mul (by norm_num) (log_pos u).ne'] at t
    linarith only [ih',t,log_two_gt_d9,weight_sqrt four]

lemma kept_weight (h : 2≤ N) (X : ℕ) :
    ∑ p ∈ kept N X, w p ≤ 20+16*log (log N) := by
  apply le_trans _ (weight_bound h)
  apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
  exact fun _ b _ => (wpos (Nat.mem_primesLE.mp b).2).le

#print axioms weight_bound
#print axioms kept_weight
end
end SigmaOsprey

/-! A partition of visits may be chosen separately for each prime, even after observing the orbit. -/

namespace SigmaOsprey
noncomputable section
open Finset Filter Real
open SigmaKestrel (close)
open scoped Classical
variable {N M k r L p : ℕ} {x : ℕ → ℕ}

def same (S : Finset ℕ) (f : ℕ → ℕ) (r : ℕ) :=
  S.filter fun i => r ≤ (S.filter fun j => j< i ∧ f j=f i).card ∧
                      r ≤ (S.filter fun j => i< j ∧ f j=f i).card

theorem ends (S : Finset ℕ) (f : ℕ → ℕ) (r : ℕ) :
    S.card ≤ (same S f r).card + (S.image f).card*(r+r) := by
  let T (a) := S.filter fun i => f i=a
  let U (a) := (T a).filter fun i => ((T a).filter fun j => j< i).card< r
  let V (a) := (T a).filter fun i => ((T a).filter fun j => i< j).card< r
  have b (a) : (U a ∪ V a).card ≤ r+r :=
    (card_union_le _ _).trans (Nat.add_le_add (SigmaKestrel.left _ _) (SigmaKestrel.right _ _))
  have s : S \ same S f r ⊆ (S.image f).biUnion (fun a => U a ∪ V a) := by
    intro i hi
    obtain ⟨v,t⟩ := mem_sdiff.mp hi
    have m : i∈T (f i) := mem_filter.mpr ⟨v,rfl⟩
    refine mem_biUnion.mpr ⟨f i,mem_image_of_mem _ v,?_⟩
    rw [mem_union]
    by_contra! h
    have l : r≤((T (f i)).filter fun j => j< i).card :=
      le_of_not_gt fun w => h.1 (mem_filter.mpr ⟨m,w⟩)
    have q : r≤((T (f i)).filter fun j => i< j).card :=
      le_of_not_gt fun w => h.2 (mem_filter.mpr ⟨m,w⟩)
    apply t
    apply mem_filter.mpr
    simpa only [T,filter_filter,and_comm] using And.intro v (And.intro l q)
  have w : (S \ same S f r).card ≤ (S.image f).card*(r+r) := by
    apply (card_le_card s).trans
    refine card_biUnion_le.trans ((sum_le_sum fun i _ => b i).trans ?_)
    simp
  rw [card_sdiff_of_subset (show same S f r ⊆ S from filter_subset _ _)] at w
  omega

#print axioms ends
end
end SigmaOsprey

/-! A fifth-root visit budget with arbitrary deletions and the exact logarithmic threshold. -/

namespace SigmaOsprey
noncomputable section
open Finset Filter Real
open SigmaKestrel (close)
open scoped Classical
variable {N M k r L p : ℕ} {x : ℕ → ℕ}

def excess (N X : ℕ) (t : ℕ → ℕ) : ℝ :=
  ∑ p ∈ kept N X, max 0 ((t p:ℝ) - 70/13*log p) * w p

lemma cover (ng : 2≤ N) (xp : 0< M) {v t : ℕ → ℕ} (B : ℕ)
    (h : ∀ p ∈ kept N M, v p ≤ t p+B) :
    (∑ p ∈ kept N M, (v p:ℝ)*w p) ≤ excess N M t +
      70/13*(3/4*log N+1/28*log M+fixed) + B*(20+16*log (log N)) := by
  have b (p) (hp : p∈kept N M) : (v p:ℝ)*w p ≤
      max 0 ((t p:ℝ) - 70/13*log p)*w p + 70/13*(log p*w p)+B*w p := by
    have a : (v p:ℝ) ≤ t p + (B:ℝ) := by exact_mod_cast h p hp
    have e : (v p:ℝ) ≤ max 0 ((t p:ℝ) - 70/13*log p) + 70/13*log p + B := by
      linarith only [a,le_max_right (0:ℝ) ((t p:ℝ) - 70/13*log p)]
    have q := mul_le_mul_of_nonneg_right e (wpos (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).le
    linarith only [q]
  have a := sum_le_sum b
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum] at a
  apply a.trans
  unfold excess
  gcongr
  · exact mass (by omega) xp
  · exact kept_weight ng M

theorem Path.allowance {d : ℕ} (y : Path x) (dp : 0< d)
    (lower : ∃ I : ℕ, ∀ i≥ I, i^(5*d+1) ≤ (x i)^d) :
    ∃ C : ℝ, ∀ N : ℕ, 1< N → ∀ t : ℕ → ℕ, ∀ B : ℕ,
      (∀ p ∈ kept N (x N), (visits x N p).card ≤ t p+B) →
      21/26*(log (x N)-5*log N) ≤ C+excess N (x N) t +
        B*(20+16*log (log N))+log (x N)/log N := by
  obtain ⟨C,b⟩ := y.budget dp lower
  refine ⟨C+70/13*fixed,?_⟩
  intro N ng t B h
  have a := cover (by omega : 2≤ N) (Nat.zero_lt_of_lt (y.pos N))
    (v:=fun p => (visits x N p).card) (t:=t) B h
  linarith only [a,b N ng]

#print axioms cover
#print axioms Path.allowance
end
end SigmaOsprey

/-! A power gain gives a positive proportion of the endpoint logarithm, uniformly in the retained visits. -/

namespace SigmaOsprey
noncomputable section
open Finset Filter Real
open SigmaKestrel (close)
open scoped Classical
variable {N M k r L p : ℕ} {x : ℕ → ℕ}

lemma margin {d X Y C E B : ℝ} (a : 0< d) (t : 0< Y)
    (h : (5*d+1)*Y≤ d*X) (large : 8*(5*d+1)≤ Y)
    (start : 16*(5*d+1)*C≤ Y)
    (cost : 16*(5*d+1)*B≤ X)
    (cap : 21/26*(X-5*Y)≤ C+E+B+X/Y) :
    X<2*(5*d+1)*E := by
  have u : 5*Y< X := by
    apply lt_of_mul_lt_mul_left _ a.le
    linarith only [t,h]
  have r : 8*(5*d+1)*(X/Y)≤ X := by
    rw [←mul_div_assoc,div_le_iff₀ t,mul_comm X Y]
    exact mul_le_mul_of_nonneg_right large (by linarith only [t,u])
  have y := mul_le_mul_of_nonneg_left cap (show 0≤5*d+1 by positivity)
  linarith only [y,r,h,t,start,cost,u]

lemma log_floor {d : ℕ} (ng : 1< N) (h : N^(5*d+1)≤ M^d) :
    (5*(d:ℝ)+1)*log N≤ d*log M := by
  have l := log_le_log (show 0<(N:ℝ)^(5*d+1) by positivity)
    (show (N:ℝ)^(5*d+1)≤(M:ℝ)^d by exact_mod_cast h)
  rw [log_pow,log_pow] at l
  push_cast at l
  exact l

theorem Path.robust {d : ℕ} (y : Path x) (dp : 0< d)
    (lower : ∃ I : ℕ, ∀ i≥ I, i^(5*d+1) ≤ (x i)^d) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ → ℕ, ∀ B : ℕ,
      16*(5*(d:ℝ)+1)*(B*(20+16*log (log N)))≤ log (x N) →
      (∀ p∈kept N (x N), (visits x N p).card ≤ t p+B) →
      log (x N)<2*(5*(d:ℝ)+1)*excess N (x N) t := by
  obtain ⟨C,b⟩ := y.allowance dp lower
  obtain ⟨I,g⟩ := lower
  have l : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop I,eventually_gt_atTop 1,
    l.eventually (eventually_ge_atTop (8*(5*(d:ℝ)+1))),
    l.eventually (eventually_ge_atTop (16*(5*(d:ℝ)+1)*C))] with N n m a c
  intro t B e r
  exact margin (by exact_mod_cast dp : 0<(d:ℝ)) (log_pos (by exact_mod_cast m))
    (log_floor m (g N n)) a c e (b N m t B r)

#print axioms margin
#print axioms log_floor
#print axioms Path.robust
end
end SigmaOsprey

/-! The excess survives two-sided recurrence in each of an arbitrary set of classes. -/

namespace SigmaOsprey
noncomputable section
open Finset Filter Real
open SigmaKestrel (close)
open scoped Classical
variable {N M k r L p : ℕ} {x : ℕ → ℕ}

def fits (d N X k r : ℕ) : Prop :=
  16*(5*(d:ℝ)+1)*((k:ℝ)*(r+r:ℕ)*(20+16*log (log N)))≤ log X

def frequent (d N X : ℕ) (t : ℕ → ℕ) : Prop :=
  log X<2*(5*(d:ℝ)+1)*excess N X t

def many (d N : ℕ) (x : ℕ → ℕ) :=
  ∀ k r, fits d N (x N) k r → ∀ t : ℕ → ℕ,
    (∀ p∈kept N (x N), (visits x N p).card ≤ t p+k*(r+r)) →
    frequent d N (x N) t

theorem Path.returns {d : ℕ} (y : Path x) (dp : 0< d)
    (lower : ∃ I : ℕ, ∀ i≥ I, i^(5*d+1) ≤ (x i)^d) :
    ∀ᶠ N : ℕ in atTop, many d N x := by
  filter_upwards [y.robust dp lower] with N h
  intro k r b t z
  apply h t (k*(r+r)) _ z
  simpa only [fits,Nat.cast_mul] using b

variable {d : ℕ}

lemma many.classes (y : many d N x) (b : fits d N (x N) k r)
    (f : ℕ → ℕ → ℕ) (h : ∀ p ∈ kept N (x N), ((visits x N p).image (f p)).card ≤ k) :
    frequent d N (x N) (fun p => (same (visits x N p) (f p) r).card) := by
  apply y k r b
  intro p hp
  exact (ends _ _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (h p hp)) _)

lemma many.nearby (y : many d N x) (b : fits d N (x N) k r)
    (w : 0< L) (e : N≤ k*L) :
    frequent d N (x N) (fun p => (close (visits x N p) r L).card) := by
  apply y k r b
  intro p _
  exact SigmaKestrel.pieces w e (filter_subset _ _) r

#print axioms Path.returns
#print axioms many.classes
#print axioms many.nearby
end
end SigmaOsprey

/-! Simultaneous localization in time and multiplicative height costs only the sum of the two counts. -/

namespace SigmaOsprey
noncomputable section
open Finset Filter Real
open SigmaKestrel (close)
open scoped Classical
variable {N M k r L p : ℕ} {x : ℕ → ℕ}

def segment (x : ℕ → ℕ) (N L k i : ℕ) := i/L + Nat.log (x N) ((x i)^k)

lemma Path.part {a : ℕ} (y : Path x) (w : 0< L) (g : 0< k) (s : N≤ a*L) (p : ℕ) :
    ((visits x N p).image (segment x N L k)).card ≤ a+k := by
  suffices e : (visits x N p).image (segment x N L k) ⊆ range (a+k) by
    simpa only [card_range] using card_le_card e
  intro m h
  obtain ⟨i,b,rfl⟩ := mem_image.mp h
  have l := mem_range.mp (mem_filter.mp b).1
  have u := (Nat.div_lt_iff_lt_mul w).mpr (l.trans_le s)
  have r : Nat.log (x N) ((x i)^k)< k :=
    (Nat.log_lt_iff_lt_pow (y.pos N) (pow_ne_zero _ (Nat.zero_lt_of_lt (y.pos i)).ne')).mpr
      (Nat.pow_lt_pow_left (y.mono l) g.ne')
  exact mem_range.mpr (Nat.add_lt_add u r)

lemma Path.together {i j : ℕ} (y : Path x) (w : 0< L) (u : i≤ j)
    (e : segment x N L k i=segment x N L k j) :
    j< i+L ∧ x j^k< x i^k*x N := by
  have a : i/L≤ j/L := Nat.div_le_div_right u
  have b : Nat.log (x N) ((x i)^k)≤ Nat.log (x N) ((x j)^k) :=
    Nat.log_mono_right (Nat.pow_le_pow_left (y.mono.monotone u) k)
  unfold segment at e
  constructor
  · have m := Nat.lt_div_mul_add (a:=j) w
    rw [show j/L=i/L by omega] at m
    exact m.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  have m := Nat.lt_pow_succ_log_self (y.pos N) ((x j)^k)
  rw [pow_succ,show Nat.log (x N) ((x j)^k)=Nat.log (x N) ((x i)^k) by omega] at m
  exact m.trans_le (Nat.mul_le_mul_right _ (Nat.pow_log_le_self _
    (pow_ne_zero _ (Nat.zero_lt_of_lt (y.pos i)).ne')))

#print axioms Path.part
#print axioms Path.together
end
end SigmaOsprey

/-! All witnesses for a counted center are themselves visits to the same prime. -/

namespace SigmaOsprey
noncomputable section
open Finset Filter Real
open SigmaKestrel (close)
open scoped Classical
variable {N M k r L p : ℕ} {x : ℕ → ℕ}

def cluster (x : ℕ → ℕ) (N L k r p : ℕ) :=
  let S := visits x N p
  S.filter fun i =>
    r ≤ (S.filter fun j => j< i ∧ i< j+L ∧ x i^k< x j^k*x N).card ∧
    r ≤ (S.filter fun j => i< j ∧ j< i+L ∧ x j^k< x i^k*x N).card

lemma Path.retained {a : ℕ} (y : Path x) (w : 0< L) (g : 0< k) (s : N≤ a*L) (p : ℕ) :
    (visits x N p).card ≤ (cluster x N L k r p).card + (a+k)*(r+r) := by
  have h : same (visits x N p) (segment x N L k) r ⊆ cluster x N L k r p := by
    intro i hi
    obtain ⟨m,b,c⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨m,b.trans (card_le_card ?_),c.trans (card_le_card ?_)⟩
    · intro j hj
      obtain ⟨d,u,e⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨d,u,y.together w u.le e⟩
    intro j hj
    obtain ⟨d,u,e⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨d,u,y.together w u.le e.symm⟩
  exact (ends _ _ _).trans (Nat.add_le_add (card_le_card h)
    (Nat.mul_le_mul_right _ (y.part w g s p)))

lemma many.localized {a d : ℕ} (z : many d N x) (y : Path x)
    (w : 0< L) (g : 0< k) (s : N≤ a*L) (b : fits d N (x N) (a+k) r) :
    frequent d N (x N) (fun p => (cluster x N L k r p).card) :=
  z (a+k) r b _ (fun p _ => y.retained w g s p)

#print axioms Path.retained
#print axioms many.localized
end
end SigmaOsprey

/-! The product of the number of classes and the requested multiplicity can approach the endpoint logarithm in exponent. -/

namespace SigmaOsprey
noncomputable section
open Finset Filter Real
open SigmaKestrel (close)
open scoped Classical
variable {N M k r L p : ℕ} {x : ℕ → ℕ}

lemma small_log {δ : ℝ} (e : 0<δ) {C : ℝ} (c : 0< C) :
    ∀ᶠ u : ℝ in atTop, C*log u ≤ u^δ := by
  filter_upwards [(isLittleO_log_rpow_atTop e).bound (inv_pos.mpr c),
    eventually_ge_atTop (1:ℝ)] with u h v
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg v),
    abs_of_nonneg (rpow_nonneg (by linarith) δ)] at h
  exact (le_inv_mul_iff₀ c).mp h

lemma Path.scales (y : Path x) (d : ℕ) {δ : ℝ} (e : 0<δ) :
    ∀ᶠ N : ℕ in atTop, ∀ k r : ℕ, (k:ℝ)*r≤(log (x N))^(1-δ) →
      fits d N (x N) k r := by
  have l : Tendsto (fun n : ℕ => log (x n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp y.mono.tendsto_atTop)
  have c : 0<1152*(5*(d:ℝ)+1) := by positivity
  filter_upwards [l.eventually (small_log e c), (tendsto_log_atTop.comp l).eventually
    (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop 1] with N h v n
  change 1 ≤ log (log (x N)) at v
  have a := log_pos (by exact_mod_cast n : (1:ℝ)< N)
  have b := log_le_log (show 0<(N:ℝ) by positivity)
    (show (N:ℝ)≤ x N by exact_mod_cast y.mono.id_le N)
  have m := log_le_log a b
  have p := a.trans_le b
  intro k r z
  have t : 32*(5*(d:ℝ)+1)*(20+16*log (log N)) ≤ log (x N)^δ := by
    have q := mul_le_mul_of_nonneg_left (show 20+16*log (log N) ≤ 36*log (log (x N)) by
      linarith only [m,v]) (show 0≤32*(5*(d:ℝ)+1) by positivity)
    linarith only [q,h]
  have q := mul_le_mul_of_nonneg_left t (show 0≤(k:ℝ)*r by positivity)
  have j := mul_le_mul_of_nonneg_right z (rpow_nonneg p.le δ)
  rw [←rpow_add p,sub_add_cancel,rpow_one] at j
  unfold fits
  push_cast
  linarith only [q,j]

#print axioms small_log
#print axioms Path.scales
end
end SigmaOsprey

/-! Local visit excess for every strictly superquintic unitary path. -/

namespace SigmaOsprey
noncomputable section
open Finset Filter Real
open SigmaKestrel (close)
open scoped Classical
variable {N M k r L p : ℕ} {x : ℕ → ℕ}

def recurrence (x : ℕ → ℕ) (d : ℕ) :=
  ∀ δ : ℝ, 0<δ → ∀ᶠ N : ℕ in atTop, ∀ a k L r : ℕ,
    0< L → 0< k → N≤ a*L →
    ((a:ℝ)+k)*r≤(log (x N))^(1-δ) →
    frequent d N (x N) (fun p => (cluster x N L k r p).card)

theorem Path.local_excess {d : ℕ} (y : Path x) (dp : 0< d)
    (lower : ∃ I : ℕ, ∀ i≥ I, i^(5*d+1) ≤ (x i)^d) : recurrence x d := by
  intro δ e
  filter_upwards [y.returns dp lower,y.scales d e] with N h g
  intro a k L r w u s v
  exact h.localized y w u s (g (a+k) r (by simpa only [Nat.cast_add] using v))

lemma frequent.large {d : ℕ} {t : ℕ → ℕ} (ng : 2≤ N) (h : frequent d N M t)
    {B : ℝ} (bn : 0≤ B) (q : 2*(5*(d:ℝ)+1)*(B*(20+16*log (log N)))≤ log M) :
    ∃ p∈kept N M, 70/13*log p+B<(t p:ℝ) := by
  by_contra! f
  have low : excess N M t ≤ B*(20+16*log (log N)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (kept_weight ng M) bn)
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    apply mul_le_mul_of_nonneg_right _ (wpos (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).le
    exact max_le bn (by linarith only [f p hp])
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left low (by positivity : 0≤2*(5*(d:ℝ)+1))).trans q)) h

#print axioms Path.local_excess
#print axioms frequent.large
end
end SigmaOsprey
