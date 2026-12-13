import Mathlib
import OAI.NumberTheory.ABC.Main

-- OpenAI, The abc conjecture, classical version, December 2026.
-- Source https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean

/-!
If a power p^e, e ≥ 6T, accounts for all but a factor of size at most
the 6T-th root of the next term y, then the primes occurring exactly
once in y have product greater than y^(1-1/T), for large y.
No condition on residues or on later iterates is needed.
-/

namespace SigmaDominant
open ArithmeticFunction Finset
open OAI.NumberTheory.ABC (radical)
open scoped ArithmeticFunction.sigma
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos393.erdos_393.R1.H1.R1.H2.lean#L61-L71 (via LTS Wiki)
lemma pairwise_of_sum (A B : ℕ) (hAB : A.Coprime B) :
    ({A, B, A + B} : Set ℕ).Pairwise Nat.Coprime := by
  have h1 : A.Coprime (A + B) := Nat.coprime_self_add_right.mpr hAB
  have h2 : B.Coprime (A + B) := Nat.coprime_add_self_right.mpr hAB.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | assumption
    | exact Nat.Coprime.symm (by assumption)

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

def Packet (X R : ℕ) : Prop :=
  ∃ a b g : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < g ∧ X ≤ g*(a+b) ∧
    g * rad (a*b*(a+b)) ≤ R

lemma Packet.mono {X R X' R' : ℕ} (h : Packet X R) (x : X' ≤ X) (r : R ≤ R') :
    Packet X' R' := by
  obtain ⟨a,b,g,ap,bp,cp,gp,big,low⟩ := h
  exact ⟨a,b,g,ap,bp,cp,gp,x.trans big,low.trans r⟩

lemma support {a g C p e h : ℕ} (eq : g*a = C*p^e) (pr : h.Prime)
    (d : h ∣ a) : h ∣ C*p := by
  have k : h ∣ C*p^e := eq ▸ dvd_mul_of_dvd_right d _
  exact pr.dvd_mul.mpr ((pr.dvd_mul.mp k).imp_right pr.dvd_of_dvd_pow)

def PowerBound (d K : ℕ) :=
  ∀ a b : ℕ, 0<a → 0<b → a.Coprime b → (a+b)^d ≤ K*(rad (a*b*(a+b)))^(d+1)

theorem power_bound {d : ℕ} (dp : 0 < d) : ∃ K, PowerBound d K := by
  have d0 : (0:ℝ)<d := by exact_mod_cast dp
  obtain ⟨K,hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul
    (1/(d:ℝ)) (by positivity)
  obtain ⟨T,t⟩ := exists_nat_gt K
  refine ⟨T^d,?_⟩
  intro a b ap bp cop
  have h := hK a b (a+b) ap bp (by omega) (pairwise_of_sum a b cop) rfl
  have l := h.le.trans (mul_le_mul_of_nonneg_right t.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have u := pow_le_pow_left₀ (Nat.cast_nonneg _) l d
  have e : (1+1/(d:ℝ))*d=((d+1:ℕ):ℝ) := by
    push_cast
    field_simp
  rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg _),e,Real.rpow_natCast] at u
  change (a+b)^d ≤ T^d * (radical (a*b*(a+b)))^(d+1)
  exact_mod_cast u

lemma packet_power {K X R d : ℕ} (abc : PowerBound d K)
    (h : Packet X R) : X^d ≤ K*R^(d+1) := by
  obtain ⟨a,b,g,ap,bp,cp,gp,high,low⟩ := h
  calc
    _ ≤ (g*(a+b))^d := Nat.pow_le_pow_left high _
    _ ≤ g^(d+1)*(K*rad (a*b*(a+b))^(d+1)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right gp (by omega)) (abc a b ap bp cp)
    _ = K*(g*rad (a*b*(a+b)))^(d+1) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)

open Real in
lemma harmonic (n : ℕ) :
    (σ 1 n : ℝ) ≤ (n:ℝ)*(1+Real.log n) := by
  have eq : (σ 1 n : ℝ) = (n:ℝ)*(∑ d ∈ n.divisors, (d:ℝ)⁻¹) := by
    rw [sigma_eq_sum_div,mul_sum,Nat.cast_sum]
    apply sum_congr rfl
    intro d hd
    rw [pow_one,Nat.cast_div (Nat.dvd_of_mem_divisors hd)
      (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'),div_eq_mul_inv]
  have sub : n.divisors ⊆ Icc 1 n :=
    fun _ h => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h, Nat.divisor_le h⟩
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (d:ℝ)⁻¹)
    sub (by intros; positivity)).trans
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    using harmonic_le_one_add_log n

open Real in
theorem sigma_power (n d : ℕ) (np : 0<n) (dp : 0<d) :
    (σ 1 n)^d ≤ (d+1)^d * n^(d+1) := by
  have d0 : (0:ℝ)<d := by exact_mod_cast dp
  have ng : (1:ℝ) ≤ n := by exact_mod_cast np
  have lg := log_le_rpow_div (Nat.cast_nonneg (α:=ℝ) n) (by positivity : (0:ℝ)<1/d)
  have ge := one_le_rpow ng (show (0:ℝ) ≤ 1/d by positivity)
  rw [div_eq_mul_inv _ (1/(d:ℝ)),one_div,inv_inv] at lg
  rw [one_div] at ge
  have up : 1+Real.log n ≤ ((d:ℝ)+1)*(n:ℝ)^(d:ℝ)⁻¹ := by linarith only [lg,ge]
  have h := (harmonic n).trans (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _))
  have hz := pow_le_pow_left₀ (Nat.cast_nonneg _) h d
  rw [mul_pow,mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg _),
    inv_mul_cancel₀ d0.ne',Real.rpow_one] at hz
  have out : (σ 1 n : ℝ)^d ≤ ((d:ℝ)+1)^d * (n:ℝ)^(d+1) := by
    rw [pow_succ (n:ℝ),mul_left_comm]
    exact hz
  exact_mod_cast out

lemma cancel {K d L y M : ℕ} (abc : PowerBound d K)
    (lp : 0<L) (w : Packet (L*y) (L*M)) : y^d ≤ K*L*M^(d+1) := by
  have v := packet_power abc w
  rw [mul_pow,mul_pow L M,pow_succ L] at v
  apply le_of_mul_le_mul_left _ (pow_pos lp d)
  exact v.trans_eq (by ring)

def singles (y : ℕ) := ∏ p ∈ y.primeFactors.filter (fun p => y.factorization p=1),p

lemma rad_le (y : ℕ) (yp : 0<y) : rad y^2 ≤ singles y*y := by
  have e (p : ℕ) (hp : p ∈ y.primeFactors) :
      p^2 ≤ (if y.factorization p=1 then p else 1)*p^y.factorization p := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have a := pr.factorization_pos_of_dvd yp.ne' (Nat.dvd_of_mem_primeFactors hp)
    split_ifs with h
    · rw [h,pow_one,pow_two]
    rw [one_mul]
    exact Nat.pow_le_pow_right pr.pos (by omega)
  unfold rad singles
  rw [←prod_pow,prod_filter]
  conv_rhs => rhs; rw [Nat.prod_primeFactors_pow_factorization yp.ne']
  rw [←prod_mul_distrib]
  gcongr with p hp
  exact e p hp

lemma rad_prime {p y : ℕ} (yp : 0<y) (pr : p.Prime) (d : p ∣ y) : p ∣ rad y :=
  dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨pr,d,yp.ne'⟩)

lemma rad_pos (y : ℕ) : 0<rad y :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem general_packet {A B p q e X Y : ℕ} (first : X=A*p^e) (last : ∀ r : ℕ, r.Prime → r ∣ Y → r ∣ B*q) (bb : 0<B)
    (pp : 0<p) (qp : 0<q) (yp : 0<Y) (lt : Y<X) :
    Packet X (A*p*(B*q)*(X-Y)) := by
  let g := X.gcd Y
  let a := Y/g
  let t := X/g
  let b := t-a
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (yp.trans lt)
  have ga : g*a=Y := Nat.mul_div_cancel' (Nat.gcd_dvd_right X Y)
  have gt : g*t=X := Nat.mul_div_cancel' (Nat.gcd_dvd_left X Y)
  have ap : 0 < a := Nat.pos_of_mul_pos_left (ga.symm ▸ yp : 0 < g*a)
  have al : a < t := lt_of_mul_lt_mul_left (by rw [ga,gt]; exact lt) (Nat.zero_le g)
  have bp : 0 < b := Nat.sub_pos_of_lt al
  have ab : a+b=t := Nat.add_sub_of_le al.le
  have cp : a.Coprime b := (Nat.coprime_sub_self_right al.le).mpr
    (Nat.coprime_div_gcd_div_gcd gp).symm
  refine ⟨a,b,g,ap,bp,cp,gp,by rw [ab,gt],?_⟩
  have gb : g*b=X-Y := by rw [←gt,←ga,←Nat.mul_sub_left_distrib]
  have aa := Nat.pos_of_mul_pos_right (first ▸ yp.trans lt : 0<A*p^e)
  have pos : 0 < A*p*(B*q)*b := by positivity
  have dv : rad (a*b*(a+b)) ∣ A*p*(B*q)*b := by
    apply (Nat.prod_primeFactors_dvd_iff pos.ne').mpr
    intro r hr
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hr
    refine Nat.mem_primeFactors.mpr ⟨pr,?_,pos.ne'⟩
    rw [ab] at d
    rcases pr.dvd_mul.mp d with k|k
    · rcases pr.dvd_mul.mp k with u|u
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (last r pr (ga ▸ dvd_mul_of_dvd_right u _)) _) _
      · exact dvd_mul_of_dvd_right u _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (support (gt.trans first) pr k) _) _
  exact (Nat.mul_le_mul_left g (Nat.le_of_dvd pos dv)).trans_eq (by rw [←gb]; ring)


lemma price_rad {K d p e S T y : ℕ} (abc : PowerBound d K)
    (pl : 1 < p) (sp : 0<S) (yp : 0<y)
    (st : y+1=S*T) (geom : T*(p-1)+1=p^(e+1)) :
    y^d ≤ K*(p-1)*(S*p*rad y*(S+(p-1)))^(d+1) := by
  have lp : 0 < p-1 := by omega
  have sub : S*p^(e+1)=(p-1)*y+(S+(p-1)) := by
    rw [←geom]
    linear_combination (p-1)*st.symm
  have l : (p-1)*y < S*p^(e+1) := by rw [sub]; omega
  have w := general_packet (A:=S) (B:=p-1) (p:=p) (q:=rad y) (e:=e+1)
    rfl (fun r pr d => pr.dvd_mul.mpr ((pr.dvd_mul.mp d).imp_right (rad_prime yp pr)))
    lp (by omega) (rad_pos y) (Nat.mul_pos lp yp) l
  rw [show S*p^(e+1)-(p-1)*y = S+(p-1) by omega] at w
  apply cancel abc lp
  exact w.mono l.le (le_of_eq (by ring))

lemma unroll_rad {K d p S y m : ℕ} (deg : d+1=2*m) (large : 2 ≤ m)
    (ps : p ≤ y) (yp : 0<y)
    (low : y^d ≤ K*(p-1)*(S*p*rad y*(S+(p-1)))^(d+1)) :
    y^(m-2) ≤ K*S^(2*m)*p^(2*m)*(S+(p-1))^(2*m)*singles y^m := by
  have t : rad y^(2*m) ≤ singles y^m*y^m := by
    rw [pow_mul,←mul_pow]
    exact Nat.pow_le_pow_left (rad_le y yp) _
  apply le_of_mul_le_mul_right _ (pow_pos yp (m+1))
  calc
    _ = y^d := by rw [←pow_add,show m-2+(m+1)=d by omega]
    _ ≤ _ := low
    _ ≤ K*y*(S*p*rad y*(S+(p-1)))^(d+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans ps))
    _ ≤ K*y*((S*p)^(2*m)*(singles y^m*y^m)*(S+(p-1))^(2*m)) := by
      rw [deg,mul_pow (S*p*rad y),mul_pow (S*p)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ t))
    _ = _ := by rw [mul_pow,pow_succ y m]; ring

lemma shift {E y a p t v w C H : ℕ} (yp : 0<y) (ap : a*p^E ≤ y)
    (ineq : y^(t+v) ≤ C*a^(w+v)*p^(E*v)*H) :
    y^t ≤ C*a^w*H := by
  apply le_of_mul_le_mul_right _ (pow_pos yp v)
  rw [←pow_add]
  calc
    _ ≤ _ := ineq
    _ = C*a^w*H*(a*p^E)^v := by rw [pow_add,pow_mul,mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ap v)

lemma regions {E S p K B d m a y H : ℕ} (mp : 2 ≤ m) (wide : 5*m ≤ E*m) (deg : d=2*(E*m))
    (yp : 0<y) (ap : a*p^E ≤ y)
    (budget : S^d ≤ B*a^(d+1))
    (price : y^(E*m-2) ≤ K*S^d*p^d*(S+(p-1))^d*H) :
    y^(E*m-(2*m+2)) ≤ K*2^d*B^2*a^(4*(E*m)+2-2*m)*H ∨
    y^(E*m-(4*m+2)) ≤ K*2^d*B*a^(2*(E*m)+1-4*m)*H := by
  rcases le_total p S with ps|sp
  · left
    apply shift (v:=2*m) yp ap
    rw [show E*m-(2*m+2)+2*m=E*m-2 by omega]
    calc
      _ ≤ _ := price
      _ ≤ K*(B*a^(d+1))*p^d*(2*S)^d*H := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K budget))
          (Nat.pow_le_pow_left (by omega) _))
      _ ≤ K*(B*a^(d+1))*p^d*(2^d*(B*a^(d+1)))*H := by
        rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ budget))
      _ = _ := by
        rw [show 4*(E*m)+2-2*m+2*m=d+1+(d+1) by omega,show E*(2*m)=d by rw [deg]; ring,pow_add a (d+1)]
        ring
  right
  apply shift (v:=4*m) yp ap
  rw [show E*m-(4*m+2)+4*m=E*m-2 by omega]
  calc
    _ ≤ _ := price
    _ ≤ K*(B*a^(d+1))*p^d*(2*p)^d*H :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K budget))
        (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by
      rw [show 2*(E*m)+1-4*m+4*m=d+1 by omega,show E*(4*m)=d+d by rw [deg]; ring,pow_add p,mul_pow]
      ring

lemma leading_rad {E K m p e a y : ℕ} (mp : 0 < m)
    (wide : 5*m ≤ E*m) (abc : PowerBound (2*(E*m)-1) K) (pr : p.Prime)
    (cp : a.Coprime p) (ap : 0<a)
    (xy : a*p^e ≤ y) (ep : 0<e)
    (st : y+1=σ 1 (a*p^e)) :
    y^(E*m-2) ≤ K*(σ 1 a)^(2*(E*m))*p^(2*(E*m))*(σ 1 a+(p-1))^(2*(E*m))*singles y^(E*m) := by
  have geom : σ 1 (p^e)*(p-1)+1=p^(e+1) := by
    rw [sigma_one_apply_prime_pow pr,geom_sum_mul_of_one_le pr.pos,
      Nat.sub_add_cancel (show 1 ≤ p^(e+1) from pow_pos pr.pos _)]
  have py := (Nat.le_self_pow (ep.ne' : e≠0) p).trans ((Nat.le_mul_of_pos_left _ ap).trans xy)
  have yp := pr.pos.trans_le py
  rw [isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right e)] at st
  have l := price_rad abc pr.one_lt (sigma_pos 1 _ ap.ne') yp st geom
  have b := unroll_rad (m:=E*m) (by omega) (by omega) py yp l
  exact b

theorem step_singles (E m : ℕ) (eg : 5≤ E) (mp : 2 ≤ m) :
    ∃ C : ℕ, ∀ a p e y : ℕ, p.Prime → a.Coprime p → 0<a →
      a*p^e ≤ y → E≤ e → y+1=σ 1 (a*p^e) →
      y^(E*m-(2*m+2)) ≤ C*a^(4*(E*m)+2-2*m)*singles y^(E*m) ∨
      y^(E*m-(4*m+2)) ≤ C*a^(2*(E*m)+1-4*m)*singles y^(E*m) := by
  have wide := Nat.mul_le_mul_right m eg
  obtain ⟨K,hK⟩ := power_bound (d:=2*(E*m)-1) (by omega)
  let B := (2*(E*m)+1)^(2*(E*m))
  let C := max (K*2^(2*(E*m))*B^2) (K*2^(2*(E*m))*B)
  refine ⟨C,?_⟩
  intro a p e y pr cp ap xy high st
  have yp := (Nat.mul_pos ap (pow_pos pr.pos e)).trans_le xy
  have atE := (Nat.mul_le_mul_left a (Nat.pow_le_pow_right pr.pos high)).trans xy
  have v := regions (B:=B) mp wide rfl yp atE (sigma_power a (2*(E*m)) ap (by omega))
    (leading_rad (by omega) wide hK pr cp ap xy (by omega) st)
  rcases v with u|u
  · exact Or.inl (u.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left ..))))
  exact Or.inr (u.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..))))


lemma squeeze {k D b C a y s d v : ℕ} (yp : 0<y)
    (h : y^D ≤ C*a^b*s^v) (hk : a^k ≤ y) (hs : s^v ≤ y^d)
    (gap : b+d*k < D*k) : y ≤ C^k := by
  apply le_of_mul_le_mul_right _ (pow_pos yp (b+d*k))
  calc
    _ = y^(b+d*k+1) := by rw [pow_succ,mul_comm]
    _ ≤ y^(D*k) := Nat.pow_le_pow_right yp gap
    _ ≤ (C*a^b*y^d)^k := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (h.trans (Nat.mul_le_mul_left _ hs)) _
    _ = C^k*((a^k)^b*y^(d*k)) := by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm b k,mul_assoc]
    _ ≤ _ := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk b))

lemma gaps {k m : ℕ} (kp : 6 ≤ k) (defm : m=k+2) :
    (4*(k*m)+2-2*m)+(k*m-6*m)*k < (k*m-(2*m+2))*k ∧
    (2*(k*m)+1-4*m)+(k*m-6*m)*k < (k*m-(4*m+2))*k := by
  have w := Nat.mul_le_mul_right m kp
  have eq (r : ℕ) (hr : r≤ k*m) : (k*m-r)*k+r*k=k*m*k := by
    rw [←add_mul,Nat.sub_add_cancel hr]
  have a := eq (6*m) w
  have b := eq (2*m+2) (by omega)
  have c := eq (4*m+2) (by omega)
  have z := Nat.sub_add_cancel (show 2*m ≤ 4*(k*m)+2 by omega)
  have u := Nat.sub_add_cancel (show 4*m ≤ 2*(k*m)+1 by omega)
  constructor
  · nlinarith only [defm,a,b,z]
  nlinarith only [defm,kp,a,c,u]

lemma monotone_step {x y : ℕ} (hx : 1<x) (st : y+1=σ 1 x) : x ≤ y := by
  have sub : ({1,x} : Finset ℕ) ⊆ x.divisors := by
    simp [insert_subset_iff,Nat.mem_divisors,show x≠0 by omega]
  have h := sum_le_sum_of_subset (f:=id) sub
  simp [show 1≠x by omega,←sigma_one_apply] at h
  omega

/-- The product of the primes occurring exactly once in the next term
exceeds y^(1−1/T). The threshold N depends only on T. -/
theorem dominant (T : ℕ) (tp : 0<T) :
    ∃ N : ℕ, ∀ a p e y : ℕ, p.Prime → a.Coprime p → 0<a →
      6*T ≤ e → y+1=σ 1 (a*p^e) → N<y → a^(6*T) ≤ y →
      y^(T-1) < singles y^T := by
  let k := 6*T
  let m := k+2
  have kp : 6≤ k := by dsimp [k]; omega
  obtain ⟨C,h⟩ := step_singles k m (by omega) (by dsimp [m]; omega)
  refine ⟨C^k,?_⟩
  intro a p e y pr cp ap large st hy ha
  by_contra! bad
  have yp := Nat.zero_lt_of_lt hy
  have xp : 1 < a*p^e := pr.one_lt.trans_le
    ((Nat.le_self_pow (by omega : e≠0) p).trans (Nat.le_mul_of_pos_left _ ap))
  have cost : singles y^(k*m) ≤ y^(k*m-6*m) := by
    have eq : k*m-6*m=(T-1)*(6*m) := by
      rw [Nat.sub_mul,Nat.one_mul,show T*(6*m)=k*m by dsimp [k]; ring]
    rw [eq,show k*m=T*(6*m) by dsimp [k]; ring,pow_mul (singles y) T,pow_mul y (T-1)]
    exact Nat.pow_le_pow_left bad _
  have g := gaps kp (show m=k+2 from rfl)
  apply hy.not_ge
  rcases h a p e y pr cp ap (monotone_step xp st) large st with u|u
  · exact squeeze yp u ha cost g.1
  exact squeeze yp u ha cost g.2


def repeated (y : ℕ) :=
  ∏ p ∈ y.primeFactors.filter (fun p => y.factorization p≠1),p^y.factorization p

def fresh (x y : ℕ) :=
  ∏ p ∈ (y.primeFactors.filter (fun p => y.factorization p=1)).filter (fun p => ¬p ∣ x), p

lemma split_single (y : ℕ) (yp : 0<y) : singles y*repeated y=y := by
  have e : singles y=∏ p ∈ y.primeFactors.filter (fun p => y.factorization p=1),
      p^y.factorization p := by
    apply prod_congr rfl
    intro p h
    rw [(mem_filter.mp h).2,pow_one]
  rw [e,repeated,prod_filter_mul_prod_filter_not y.primeFactors (fun p => y.factorization p=1)]
  exact (Nat.prod_primeFactors_pow_factorization yp.ne').symm

lemma split_fresh {a p : ℕ} (ap : 0<a) (pp : 0<p) (e y : ℕ) :
    singles y ≤ a*p*fresh (a*p^e) y := by
  let R := y.primeFactors.filter (fun q => y.factorization q=1)
  let S := R.filter (fun q => q ∣ a*p^e)
  have sub : S ⊆ (a*p).primeFactors := by
    intro q h
    obtain ⟨hr,d⟩ := mem_filter.mp h
    have pr := Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1
    exact Nat.mem_primeFactors.mpr ⟨pr,pr.dvd_mul.mpr
      ((pr.dvd_mul.mp d).imp_right pr.dvd_of_dvd_pow),(Nat.mul_pos ap pp).ne'⟩
  have low : (∏ q ∈ S,q) ≤ a*p := Nat.le_of_dvd (Nat.mul_pos ap pp)
    ((Finset.prod_dvd_prod_of_subset S (a*p).primeFactors id sub).trans (Nat.prod_primeFactors_dvd _))
  have eq : singles y=(∏ q ∈ S,q)*fresh (a*p^e) y :=
    (prod_filter_mul_prod_filter_not R (fun q => q ∣ a*p^e) id).symm
  rw [eq]
  exact Nat.mul_le_mul_right _ low

theorem repeated_bound (T : ℕ) (tp : 0<T) :
    ∃ N : ℕ, ∀ a p e y : ℕ, p.Prime → a.Coprime p → 0<a →
      6*T ≤ e → y+1=σ 1 (a*p^e) → N<y → a^(6*T) ≤ y →
      repeated y^T < y := by
  obtain ⟨N,k⟩ := dominant T tp
  refine ⟨N,?_⟩
  intro a p e y pr cp ap high st late small
  have h := k a p e y pr cp ap high st late small
  have yp := Nat.zero_lt_of_lt late
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (singles y^T))
  rw [←mul_pow,split_single _ yp]
  exact (show y^T=y^(T-1)*y by rw [←pow_succ,Nat.sub_add_cancel tp]).trans_lt
    (Nat.mul_lt_mul_of_pos_right h yp)

/-- The lower bound persists if primes already present in the input are discarded. -/
theorem fresh_bound (T : ℕ) (tp : 0<T) :
    ∃ N : ℕ, ∀ a p e y : ℕ, p.Prime → a.Coprime p → 0<a →
      12*T ≤ e → y+1=σ 1 (a*p^e) → N<y → a^(12*T) ≤ y →
      y^(T-1) < fresh (a*p^e) y^T := by
  obtain ⟨N,k⟩ := dominant (2*T) (by omega)
  refine ⟨N,?_⟩
  intro a p e y pr cp ap high st late small
  rw [show 6*(2*T)=12*T by omega] at k
  have h := k a p e y pr cp ap high st late small
  have xp : 1 < a*p^e := pr.one_lt.trans_le
    ((Nat.le_self_pow (by omega : e≠0) p).trans (Nat.le_mul_of_pos_left _ ap))
  have psmall := (Nat.pow_le_pow_right pr.pos high).trans
    ((Nat.le_mul_of_pos_left _ ap).trans (monotone_step xp st))
  have mx : max a p ^ (12*T) ≤ y := by
    rcases le_total a p with v|v
    · rw [max_eq_right v]; exact psmall
    rw [max_eq_left v]; exact small
  have bound : (a*p)^(2*T) ≤ y := calc
    _ ≤ (max a p^2)^(2*T) :=
      Nat.pow_le_pow_left (by rw [pow_two]; exact Nat.mul_le_mul (le_max_left ..) (le_max_right ..)) _
    _ ≤ _ := by
      rw [←pow_mul]
      exact (Nat.pow_le_pow_right (ap.trans_le (le_max_left a p)) (by omega : 2*(2*T)≤12*T)).trans mx
  by_contra! bad
  apply h.not_ge
  calc
    _ ≤ (a*p*fresh (a*p^e) y)^(2*T) := Nat.pow_le_pow_left (split_fresh ap pr.pos e y) _
    _ ≤ y*(y^(T-1))^2 := by
      rw [mul_pow]
      apply Nat.mul_le_mul bound
      rw [mul_comm 2 T,pow_mul]
      exact Nat.pow_le_pow_left bad 2
    _ = _ := by rw [←pow_mul,←pow_succ',show (T-1)*2+1=2*T-1 by omega]

#print axioms dominant
#print axioms repeated_bound
#print axioms fresh_bound
end
end SigmaDominant
