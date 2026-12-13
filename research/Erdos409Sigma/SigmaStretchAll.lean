import SigmaDominant

/-! Large exponent spacing for odd orbits and the height of any intervening string of simple factors. -/

namespace SigmaStretch
open ArithmeticFunction Finset SigmaDominant
open scoped ArithmeticFunction.sigma
noncomputable section

theorem odd_sigma_of_two_power (e : ℕ) : σ 1 (2 ^ e) + 1 = 2 ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (e+1)]
    omega

theorem even_step_square {t : ℕ} (ht : 0 < t) : Even (σ 1 (t^2) - 1) := by
  have hn := (pow_pos ht 2).ne'
  have hs : ((σ 1 (t^2) : ℕ) : ZMod 2) = 1 := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn, Nat.cast_prod]
    apply Finset.prod_eq_one
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases h2 : p = 2
    · subst p
      simp only [mul_one, ← sigma_one_apply_prime_pow Nat.prime_two]
      rw [← ZMod.natCast_mod _ 2]
      have h := odd_sigma_of_two_power ((t^2).factorization 2)
      have he : 2 ∣ 2 ^ ((t^2).factorization 2+1) := dvd_pow_self 2 (by omega)
      rw [show σ 1 (2^((t^2).factorization 2)) % 2 = 1 by omega]
      rfl
    · have hodd := hpr.eq_two_or_odd.resolve_left h2
      have hc : (p : ZMod 2) = 1 := by rw [← ZMod.natCast_mod p 2, hodd]; rfl
      simp [hc, Nat.factorization_pow, show (2 : ZMod 2) = 0 by decide]
  have hmod : σ 1 (t^2) % 2 = 1 := (ZMod.natCast_eq_natCast_iff (σ 1 (t^2)) 1 2).mp hs
  exact ⟨(σ 1 (t^2)) / 2, by omega⟩

lemma sigma_odd {a : ℕ} (ap : 0<a) (sq : IsSquare a) : Odd (σ 1 a) := by
  obtain ⟨u,hu⟩ := sq
  rw [←pow_two] at hu
  subst a
  have t := even_step_square (show 0<u by nlinarith)
  have s := sigma_pos 1 _ ap.ne'
  exact Nat.odd_iff.mpr (by have := Nat.even_iff.mp t; omega)

lemma prime_budget {r v : ℕ} (pr : r.Prime) (lo : 3 ≤ r) (vl : 2 ≤ v) :
    (∑ j ∈ range (v+1), r^j)^5 ≤ (r^v)^6 := by
  let S := ∑ j ∈ range (v+1), r^j
  have geom : S*(r-1)+1=r^v*r := by
    rw [←pow_succ]
    exact (congrArg (· + 1) (geom_sum_mul_of_one_le pr.pos (n:=v+1))).trans
      (Nat.sub_add_cancel (pow_pos pr.pos _))
  have le : 2*S ≤ 3*r^v := by
    apply le_of_mul_le_mul_right _ (show 0<r-1 by omega)
    have t := Nat.mul_le_mul_left (r^v) (show 2*r ≤ 3*(r-1) by omega)
    linear_combination 2*geom + t
  have nine : 9 ≤ r^v := (Nat.pow_le_pow_left lo 2).trans (Nat.pow_le_pow_right pr.pos vl)
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^5 by decide)
  rw [←mul_pow]
  change (2*S)^5 ≤ _
  calc
    _ ≤ _ := Nat.pow_le_pow_left le 5
    _ = 3^5*(r^v)^5 := mul_pow _ _ _
    _ ≤ 2^5*r^v*(r^v)^5 := Nat.mul_le_mul_right _ (by norm_num; omega)
    _ = _ := by ring

theorem fifth {c : ℕ} (co : Odd c) (sq : IsSquare c) (cl : 1<c) :
    (σ 1 c)^5 ≤ c^6 := by
  have nz : c ≠ 0 := by omega
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul nz]
  conv_rhs => lhs; rw [Nat.prod_primeFactors_pow_factorization nz]
  simp only [mul_one,←prod_pow]
  gcongr ∏ r ∈ _, ?_ with r hr
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hr
  apply prime_budget pr
  · have at2 := pr.two_le
    rw [Nat.odd_iff] at co
    by_contra! h
    rw [show r=2 by omega] at d
    omega
  have v := pr.factorization_pos_of_dvd nz d
  obtain ⟨b,h⟩ := sq
  rw [←pow_two] at h
  rw [h,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at v ⊢
  omega

lemma above {c : ℕ} (cp : 0<c) : c ≤ σ 1 c := by
  rw [sigma_one_apply]
  exact single_le_sum (f:=fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,cp.ne'⟩)

lemma weighted {c s : ℕ} (lo : 4 ≤ c) (b : s^5 ≤ c^6) : 2*s^2 ≤ c^3 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  calc
    _ = 2^5*(s^5)^2 := by ring
    _ ≤ c^3*(c^6)^2 := Nat.mul_le_mul
      ((show 2^5 ≤ (4:ℕ)^3 by decide).trans (Nat.pow_le_pow_left lo _)) (Nat.pow_le_pow_left b _)
    _ = _ := by ring

lemma four {c : ℕ} (sq : IsSquare c) (cl : 1<c) : 4 ≤ c := by
  obtain ⟨v,rfl⟩ := sq
  have l : 2 ≤ v := by nlinarith
  exact Nat.mul_le_mul l l

def toll : ℕ := 2^18*37^36

lemma toll_pos : 0<toll := by unfold toll; positivity

lemma cube {Q M : ℕ} (h : Q^5 ≤ M^6) (mp : 0<M) : Q^2 ≤ M^3 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  rw [←pow_mul,mul_comm 2 5,pow_mul]
  exact (Nat.pow_le_pow_left h 2).trans (by
    rw [←pow_mul,←pow_mul]; exact Nat.pow_le_pow_right mp (by decide))

lemma cost_step {M Q R c s : ℕ} (mp : 0<M) (h : Q^5 ≤ M^6)
    (s5 : s^5 ≤ c^6) (s36 : s^36 ≤ 37^36*c^37) (lo : 4 ≤ c)
    (le : (Q^2*(R+1))^18 ≤ toll*M^55) :
    ((Q*s)^2*(R+c+1))^18 ≤ toll*(M*c)^55 := by
  have cp : 0<c := by omega
  let A := s^2*(Q^2*(R+1))
  let B := Q^2*c*s^2
  have eq : (Q*s)^2*(R+c+1)=A+B := by unfold A B; ring
  rw [eq]
  rcases le_total B A with ba|ab
  · calc
      _ ≤ (2*A)^18 := Nat.pow_le_pow_left (by omega) _
      _ = (2*s^2)^18*(Q^2*(R+1))^18 := by rw [←mul_pow]; unfold A; ring
      _ ≤ (c^3)^18*(toll*M^55) := Nat.mul_le_mul (Nat.pow_le_pow_left (weighted lo s5) _) le
      _ ≤ c^55*(toll*M^55) := Nat.mul_le_mul_right _ (by
        rw [←pow_mul]; exact Nat.pow_le_pow_right cp (by decide))
      _ = _ := by rw [mul_pow]; ac_rfl
  calc
    _ ≤ (2*B)^18 := Nat.pow_le_pow_left (by omega) _
    _ = 2^18*((Q^2)^18*c^18*s^36) := by unfold B; rw [mul_pow,mul_pow,mul_pow,←pow_mul s]
    _ ≤ 2^18*(M^55*c^18*(37^36*c^37)) := by
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ ?_) s36)
      apply (Nat.pow_le_pow_left (cube h mp) _).trans
      rw [←pow_mul]
      exact Nat.pow_le_pow_right mp (by decide)
    _ = _ := by
      unfold toll
      ring

structure Span (M Q R Z y Y : ℕ) : Prop where
  mp : 0<M
  square : IsSquare M
  odd : Odd Q
  mq : M ≤ Q
  small : Q^5 ≤ M^6
  cost : (Q^2*(R+1))^18 ≤ toll*M^55
  err : Z ≤ Q*R
  eqn : Q*y+Z=M*Y

theorem base (y : ℕ) : Span 1 1 0 0 y y := by
  have t : 1 ≤ toll := toll_pos
  exact ⟨by decide,⟨1,rfl⟩,by decide,le_rfl,by decide,by simpa using t,by decide,by simp⟩

lemma offset {M Q R Z c s : ℕ} (mc : M ≤ Q) (bound : Z ≤ Q*R) :
    s*Z + M*c*(s-1) ≤ (Q*s)*(R+c) := by
  calc
    _ ≤ s*(Q*R)+Q*c*s := Nat.add_le_add (Nat.mul_le_mul_left s bound)
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ mc) (Nat.sub_le ..))
    _ = _ := by ring

theorem Span.next {M Q R Z y x c s p Y : ℕ} (h : Span M Q R Z y x)
    (co : Odd c) (sq : IsSquare c) (cl : 1<c) (sv : s=σ 1 c)
    (val : x=c*p) (step : Y+1=s*(p+1)) :
    Span (M*c) (Q*s) (R+c) (s*Z+M*c*(s-1)) y Y := by
  subst s
  have cp : 0<c := by omega
  have b := fifth co sq cl
  have a := above cp
  refine ⟨Nat.mul_pos h.mp cp,h.square.mul sq,h.odd.mul (sigma_odd cp sq),
    Nat.mul_le_mul h.mq a,?_,cost_step h.mp h.small b (sigma_power c 36 cp (by decide))
      (four sq cl) h.cost,offset h.mq h.err,?_⟩
  · rw [mul_pow,mul_pow]
    exact Nat.mul_le_mul h.small b
  have t := h.eqn
  rw [val] at t
  have sn : (σ 1 c-1)+1 = σ 1 c := Nat.sub_add_cancel (by omega)
  linear_combination (σ 1 c)*t - M*c*step + M*c*sn

def Covers (A X : ℕ) : Prop := ∀ r : ℕ, r.Prime → r ∣ X → r ∣ A

theorem any_packet {A B X Y : ℕ} (first : Covers A X) (last : Covers B Y) (aa : 0<A) (bb : 0<B)
    (yp : 0<Y) (lt : Y<X) : Packet X (A*B*(X-Y)) := by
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
  have pos : 0 < A*B*b := by positivity
  have dv : rad (a*b*(a+b)) ∣ A*B*b := by
    apply (Nat.prod_primeFactors_dvd_iff pos.ne').mpr
    intro r hr
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hr
    refine Nat.mem_primeFactors.mpr ⟨pr,?_,pos.ne'⟩
    rw [ab] at d
    rcases pr.dvd_mul.mp d with k|k
    · rcases pr.dvd_mul.mp k with u|u
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (last r pr (ga ▸ dvd_mul_of_dvd_right u _)) _) _
      · exact dvd_mul_of_dvd_right u _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (first r pr (gt ▸ dvd_mul_of_dvd_right k _)) _) _
  exact (Nat.mul_le_mul_left g (Nat.le_of_dvd pos dv)).trans_eq (by rw [←gb]; ring)

theorem two_sided {A B X Y D : ℕ} (first : Covers A X) (last : Covers B Y)
    (aa : 0<A) (bb : 0<B) (xp : 0<X) (yp : 0<Y) (ne : X ≠ Y)
    (l : X ≤ Y+D) (r : Y ≤ X+D) : Packet Y (A*B*D) := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · apply (any_packet last first bb aa xp lt).mono le_rfl
    rw [mul_comm B]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (any_packet first last aa bb yp lt).mono lt.le (Nat.mul_le_mul_left _ (by omega))

lemma distance {X W L S Q R Z p : ℕ} (h : X+Z*L=W+Q*(S+L))
    (b : Z ≤ Q*R) (l : L ≤ p) :
    X ≤ W+2*Q*max S ((R+1)*p) ∧ W ≤ X+2*Q*max S ((R+1)*p) := by
  have t := le_max_left S ((R+1)*p)
  have u := le_max_right S ((R+1)*p)
  have k : p ≤ (R+1)*p := Nat.le_mul_of_pos_left p (Nat.succ_pos R)
  have v : Q*(S+L) ≤ 2*Q*max S ((R+1)*p) := by
    rw [mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have w : Z*L ≤ 2*Q*max S ((R+1)*p) := calc
    _ ≤ Q*(R+1)*p := Nat.mul_le_mul (b.trans (Nat.mul_le_mul_left _ (Nat.le_succ R))) l
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul (by omega) u
  omega

theorem Span.bridge {M Q R Z y Y S T p e v : ℕ} (h : Span M Q R Z y Y)
    (mv : M=v^2) (so : Odd S) (po : Odd p) (pl : 1<p) (yp : 0<Y)
    (st : y+1=S*T) (geom : T*(p-1)+1=p^e) :
    Packet ((p-1)*(M*Y))
      ((p-1)*(2*S*p*(v*rad Y)*(Q^2*max S ((R+1)*p)))) := by
  have mp := h.mp
  have vp : 0<v := by rw [mv] at mp; exact Nat.pos_of_ne_zero fun hz => by simp [hz] at mp
  have qp := h.odd.pos
  have sp := so.pos
  have lp : 0 < p-1 := by omega
  have rp := rad_pos Y
  have ne : Q*S*p^e ≠ (p-1)*(M*Y) := by
    intro eq
    have pd : 2 ∣ p-1 := by have := Nat.odd_iff.mp po; omega
    have k : 2 ∣ Q*S*p^e := eq.symm ▸ dvd_mul_of_dvd_left pd _
    have o := Nat.odd_iff.mp ((h.odd.mul so).mul (po.pow (n:=e)))
    omega
  have cross : Q*S*p^e+Z*(p-1)=(p-1)*(M*Y)+Q*(S+(p-1)) := by
    rw [←geom]
    linear_combination (p-1)*h.eqn - Q*(p-1)*st
  obtain ⟨l,r⟩ := distance cross h.err (Nat.sub_le ..)
  have first : Covers (Q*S*p) (Q*S*p^e) :=
    fun _ pr d => pr.dvd_mul.mpr ((pr.dvd_mul.mp d).imp_right pr.dvd_of_dvd_pow)
  have last : Covers ((p-1)*(v*rad Y)) ((p-1)*(M*Y)) := by
    rw [mv]
    intro r pr d
    exact pr.dvd_mul.mpr ((pr.dvd_mul.mp d).imp_right fun k =>
      pr.dvd_mul.mpr ((pr.dvd_mul.mp k).imp pr.dvd_of_dvd_pow (rad_prime yp pr)))
  exact (two_sided first last (by positivity) (by positivity) (by positivity) (by positivity)
    ne l r).mono le_rfl (le_of_eq (by ring))

set_option exponentiation.threshold 2500 in
lemma separate {Y M p S J K v b : ℕ}
    (yp : 0<Y) (mp : 0<M) (mv : M=v^2) (py : p ≤ Y)
    (low : (M*Y)^719 ≤ K*(p-1)*(b*S*p*(v*rad Y)*J)^720) :
    M^359*Y^358 ≤ K*b^720*S^720*p^720*J^720*singles Y^360 := by
  have t : (v*rad Y)^720 ≤ M^360*(singles Y*Y)^360 := by
    rw [show 720=2*360 by decide,pow_mul,mul_pow,←mv,mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rad_le Y yp) _)
  apply le_of_mul_le_mul_right _ (show 0 < M^360*Y^361 by positivity)
  calc
    _ = (M*Y)^719 := by ring
    _ ≤ _ := low
    _ ≤ K*Y*((b*S*p)^720*(M^360*(singles Y*Y)^360)*J^720) := by
      rw [mul_pow (b*S*p*(v*rad Y)),mul_pow (b*S*p)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.sub_le p 1).trans py))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ t))
    _ = _ := by ring

set_option exponentiation.threshold 2500 in
lemma left_height {M Y a p S Q K B H : ℕ} (yp : 0<Y) (mp : 0<M) (py : a*p^9 ≤ Y)
    (sm : Q^5 ≤ M^6) (sa : S^720 ≤ B*a^721)
    (h : M^359*Y^358 ≤ K*S^720*p^720*(Q^2*S)^720*H) :
    Y^278 ≤ K*B^2*a^1362*(M^1369*H) := by
  have q : (Q^2)^720 ≤ M^1728 := by
    rw [←pow_mul,show 2*720=5*288 by decide,show 1728=6*288 by decide,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left sm _
  apply shift (v:=80) yp py
  apply le_of_mul_le_mul_left _ (pow_pos mp 359)
  calc
    _ ≤ _ := h
    _ ≤ K*(B*a^721)*p^720*(M^1728*(B*a^721))*H := by
      rw [mul_pow (Q^2)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K sa)) (Nat.mul_le_mul q sa))
    _ = _ := by ring

set_option exponentiation.threshold 2500 in
lemma right_height {M Y a p S J K D B H : ℕ} (yp : 0<Y) (mp : 0<M) (py : a*p^9 ≤ Y)
    (sm : J^18 ≤ D*M^55) (sa : S^720 ≤ B*a^721)
    (h : M^359*Y^358 ≤ K*S^720*p^720*(J*p)^720*H) :
    Y^198 ≤ K*B*D^40*a^561*(M^1841*H) := by
  have q : J^720 ≤ D^40*M^2200 := by
    rw [show 720=18*40 by decide,show 2200=55*40 by decide,pow_mul,pow_mul M,←mul_pow]
    exact Nat.pow_le_pow_left sm _
  apply shift (v:=160) yp py
  apply le_of_mul_le_mul_left _ (pow_pos mp 359)
  calc
    _ ≤ _ := h
    _ ≤ K*(B*a^721)*p^720*(D^40*M^2200*p^720)*H := by
      rw [mul_pow J]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K sa)) (Nat.mul_le_mul_right _ q))
    _ = _ := by ring

lemma root_bound {C D Y n a M h u w z i j k : ℕ}
    (np : 0<n) (ap : 0<a) (mp : 0<M) (hp : 0<h)
    (dc : D ≤ C) (au : u ≤ i*n) (mw : w ≤ j*n) (hz : z ≤ k*n)
    (ineq : Y^n ≤ D*a^u*(M^w*h^z)) :
    Y ≤ C*(a^i*M^j)*h^k := by
  apply (Nat.pow_le_pow_iff_left np.ne').mp
  calc
    _ ≤ _ := ineq
    _ ≤ C^n*a^(i*n)*(M^(j*n)*h^(k*n)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (dc.trans (Nat.le_self_pow np.ne' C))
        (Nat.pow_le_pow_right ap au))
        (Nat.mul_le_mul (Nat.pow_le_pow_right mp mw) (Nat.pow_le_pow_right hp hz))
    _ = _ := by rw [pow_mul,pow_mul,pow_mul,mul_pow (C*_ ),mul_pow C,mul_pow]; ac_rfl

lemma single_pos (Y : ℕ) : 0<singles Y :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

def weight (a M : ℕ) : ℕ := max (a^5*M^5) (a^3*M^10)

set_option exponentiation.threshold 2500 in
theorem height :
    ∃ C : ℕ, 0<C ∧ ∀ M Q R Z y Y a p e : ℕ, Span M Q R Z y Y →
    0<a → p.Prime → Odd p → Odd (σ 1 a) → 9≤e → a*p^e ≤ Y →
    y+1=σ 1 a*σ 1 (p^e) → Y ≤ C*weight a M*singles Y^2 := by
  obtain ⟨K,abc⟩ := power_bound (d:=719) (by decide)
  let B := (720+1)^720
  let U := K*2^720
  let C := max (U*B^2) (U*B*toll^40)+1
  have cp : 0<C := Nat.succ_pos _
  refine ⟨C,cp,?_⟩
  intro M Q R Z y Y a p e h ap pr po so high xy step
  have geom : σ 1 (p^e)*(p-1)+1=p^(e+1) := by
    rw [sigma_one_apply_prime_pow pr,geom_sum_mul_of_one_le pr.pos,
      Nat.sub_add_cancel (show 1 ≤ p^(e+1) from pow_pos pr.pos _)]
  have py := (Nat.le_self_pow (by omega : e≠0) p).trans ((Nat.le_mul_of_pos_left _ ap).trans xy)
  have yp := pr.pos.trans_le py
  have low := (Nat.mul_le_mul_left a (Nat.pow_le_pow_right pr.pos high)).trans xy
  obtain ⟨v,mv⟩ := h.square
  rw [←pow_two] at mv
  have w := h.bridge mv so po pr.one_lt yp step geom
  have lp : 0<p-1 := by have := pr.one_lt; omega
  have u := separate yp h.mp mv py (SigmaDominant.cancel abc lp w)
  have s := sigma_power a 720 ap (by decide)
  rcases le_total ((R+1)*p) (σ 1 a) with ps|sp
  · rw [max_eq_left ps] at u
    have l := left_height yp h.mp low h.small s u
    have dc : U*B^2 ≤ C := (le_max_left ..).trans (Nat.le_succ _)
    have r := root_bound (i:=5) (j:=5) (k:=2) (by decide) ap h.mp (single_pos Y)
      dc (by decide) (by decide) (by decide) l
    exact r.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left ..)))
  rw [max_eq_right sp,←mul_assoc (Q^2)] at u
  have l := right_height yp h.mp low h.cost s u
  have dc : U*B*toll^40 ≤ C := (le_max_right ..).trans (Nat.le_succ _)
  have r := root_bound (i:=3) (j:=10) (k:=2) (by decide) ap h.mp (single_pos Y)
    dc (by decide) (by decide) (by decide) l
  exact r.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right ..)))

def Simple (x c : ℕ) : Prop := Odd c ∧ IsSquare c ∧ 1<c ∧
  ∃ p : ℕ, p.Prime ∧ c.Coprime p ∧ x=c*p

lemma Simple.step {M Q R Z y x Y c : ℕ} (h : Simple x c) (s : Span M Q R Z y x)
    (st : Y+1=σ 1 x) :
    Span (M*c) (Q*σ 1 c) (R+c) (σ 1 c*Z+M*c*(σ 1 c-1)) y Y := by
  obtain ⟨co,sq,cl,p,pr,cp,rfl⟩ := h
  have f : σ 1 p=p+1 := by
    simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) pr
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,f] at st
  exact s.next co sq cl rfl rfl st

lemma interval {x c : ℕ → ℕ} {l j : ℕ} (lj : l ≤ j)
    (mid : ∀ k, l ≤ k → k < j → Simple (x k) (c k))
    (st : ∀ k, l ≤ k → k < j → x (k+1)+1=σ 1 (x k)) :
    ∃ Q R Z : ℕ, Span (∏ k ∈ Ico l j, c k) Q R Z (x l) (x j) := by
  induction j,lj using Nat.le_induction with
  | base =>
    rw [Ico_self,prod_empty]
    exact ⟨_,_,_,base _⟩
  | succ j lj ih =>
    obtain ⟨Q,R,Z,s⟩ := ih (fun k a b => mid k a (by omega)) (fun k a b => st k a (by omega))
    rw [prod_Ico_succ_top lj]
    exact ⟨_,_,_,(mid j lj (by omega)).step s (st j lj (by omega))⟩

def Strong (x a : ℕ) := 0<a ∧ IsSquare a ∧ ∃ p e : ℕ, p.Prime ∧
  Odd p ∧ a.Coprime p ∧ 9≤e ∧ x=a*p^e

theorem interval_height :
    ∃ C : ℕ, 0<C ∧ ∀ (x c : ℕ → ℕ) (i j : ℕ),
      i<j → x i ≤ x j → Strong (x i) (c i) →
      (∀ k, i<k → k<j → Simple (x k) (c k)) →
      (∀ k, i≤k → k<j → x (k+1)+1=σ 1 (x k)) →
      x j ≤ C*weight (c i) (∏ k ∈ Ico (i+1) j, c k)*singles (x j)^2 := by
  obtain ⟨C,cp,w⟩ := height
  refine ⟨C,cp,?_⟩
  intro x c i j ij xy h mid st
  obtain ⟨ap,sq,p,e,pr,po,ca,he,val⟩ := h
  obtain ⟨Q,R,Z,s⟩ := interval (l:=i+1) (j:=j) ij mid (fun k a b => st k (by omega) b)
  apply w _ _ _ _ _ _ _ p e s ap pr po (sigma_odd ap sq) he (val ▸ xy)
  rw [st i le_rfl ij,val,isMultiplicative_sigma.map_mul_of_coprime (ca.pow_right e)]

lemma square_singles {Y : ℕ} (sq : IsSquare Y) : singles Y=1 := by
  obtain ⟨u,hu⟩ := sq
  rw [←pow_two] at hu
  apply prod_eq_one
  intro r hr
  have t := (mem_filter.mp hr).2
  rw [hu,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at t
  omega

lemma Strong.singles_eq {x a : ℕ} (h : Strong x a) : singles x=1 := by
  obtain ⟨ap,sq,p,e,pr,_,_,he,val⟩ := h
  obtain ⟨u,hu⟩ := sq
  rw [←pow_two] at hu
  apply prod_eq_one
  intro r hr
  have t := (mem_filter.mp hr).2
  rw [val,Nat.factorization_mul ap.ne' (pow_pos pr.pos e).ne',
    Finsupp.add_apply,hu,Nat.factorization_pow,Nat.factorization_pow,
    Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at t
  by_cases z : p.factorization r=0
  · rw [z,mul_zero] at t
    omega
  have l := Nat.le_mul_of_pos_right e (Nat.pos_of_ne_zero z)
  omega

structure Pattern (x c : ℕ → ℕ) : Prop where
  inc : StrictMono x
  step : ∀ i, x (i+1)+1=σ 1 (x i)
  split : ∀ i, Simple (x i) (c i) ∨ Strong (x i) (c i)

namespace Pattern

variable {x c : ℕ → ℕ} (s : Pattern x c)
include s

lemma cp (i : ℕ) : 0<c i := by
  rcases s.split i with h|h
  · exact h.1.pos
  exact h.1

lemma xp (i : ℕ) : 0<x i := by
  have a := s.cp i
  rcases s.split i with ⟨_,_,_,p,pr,_,v⟩|⟨_,_,p,e,pr,_,_,_,v⟩
  · rw [v]; exact Nat.mul_pos a pr.pos
  rw [v]; exact Nat.mul_pos a (pow_pos pr.pos _)

lemma first {i j : ℕ} (ij : i<j) (sj : Strong (x j) (c j)) :
    ∃ k, i<k ∧ k≤j ∧ Strong (x k) (c k) ∧
      ∀ m, i < m → m < k → Simple (x m) (c m) := by
  classical
  have ex : ∃ k, i<k ∧ Strong (x k) (c k) := ⟨j,ij,sj⟩
  obtain ⟨l,h⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,l,Nat.find_min' ex ⟨ij,sj⟩,h,?_⟩
  intro m im mk
  exact (s.split m).resolve_right fun sm => Nat.find_min ex mk ⟨im,sm⟩

end Pattern

lemma weight_le {a M : ℕ} (ap : 0<a) (mp : 0<M) : weight a M ≤ (a*M)^10 := by
  rw [mul_pow]
  exact max_le (Nat.mul_le_mul (Nat.pow_le_pow_right ap (by decide))
    (Nat.pow_le_pow_right mp (by decide)))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ap (by decide)))

def PairBound (C : ℕ) : Prop :=
  ∀ (x c : ℕ → ℕ), Pattern x c → ∀ i j : ℕ, i<j →
    Strong (x i) (c i) → Strong (x j) (c j) → x i < C*(∏ r ∈ Ico i j, c r)^10

theorem pairs : ∃ C : ℕ, 0<C ∧ PairBound C := by
  obtain ⟨C,cp,h⟩ := interval_height
  refine ⟨C,cp,?_⟩
  intro x c s i j ij si sj
  obtain ⟨k,ik,kj,sk,mid⟩ := s.first ij sj
  have a := h x c i k ik (s.inc ik).le si mid (fun m _ _ => s.step m)
  rw [sk.singles_eq,one_pow,mul_one] at a
  apply lt_of_lt_of_le (s.inc ik)
  apply a.trans
  apply Nat.mul_le_mul_left
  apply (weight_le (s.cp i) (prod_pos (fun u _ => s.cp u))).trans
  apply Nat.pow_le_pow_left
  rw [←prod_eq_prod_Ico_succ_bot ik]
  exact (show ∏ r ∈ Ico i k, c r ≤ ∏ r ∈ Ico i j, c r from by
    clear ij sj
    induction j,kj using Nat.le_induction with
    | base => exact le_rfl
    | succ j kj ih =>
      rw [prod_Ico_succ_top (ik.le.trans kj)]
      exact ih.trans (Nat.le_mul_of_pos_right _ (s.cp j)))

lemma PairBound.gap {C B : ℕ} (w : PairBound C) {x c : ℕ → ℕ} (s : Pattern x c)
    {i j : ℕ} (ij : i<j) (si : Strong (x i) (c i)) (sj : Strong (x j) (c j))
    (bound : ∀ k, i≤k → k<j → c k ≤ B) : x i < C*B^(10*(j-i)) := by
  have le : (∏ r ∈ Ico i j, c r) ≤ B^(j-i) := calc
    _ ≤ ∏ _r ∈ Ico i j, B := by
      gcongr with r hr
      exact bound r (mem_Ico.mp hr).1 (mem_Ico.mp hr).2
    _ = _ := by rw [prod_const,Nat.card_Ico]
  rw [mul_comm 10,pow_mul]
  exact (w x c s i j ij si sj).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/273659
lemma divisor_gain {n d : ℕ} (hd : d ∣ n) (hd1 : 1 < d) (hlt : d < n) :
    n+d ≤ (σ 1 n - 1) := by
  have hs : ({1,d,n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, hd, show n≠0 by omega]
  have h := Finset.sum_le_sum_of_subset (f := id) hs
  simp [show 1≠d by omega, show 1≠n by omega, hlt.ne, ← sigma_one_apply] at h
  omega

theorem Simple.gain {x c B Y : ℕ} (h : Simple x c) (cb : c ≤ B^2)
    (step : Y+1=σ 1 x) : x+B*x ≤ B*Y := by
  obtain ⟨_,sq,cl,p,pr,_,rfl⟩ := h
  obtain ⟨u,rfl⟩ := sq
  have ul : 1<u := by nlinarith
  have ub : u ≤ B := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (by rwa [pow_two])
  have up := pr.pos
  have dp : 0<u*p := by positivity
  rw [mul_assoc] at step ⊢
  have g := divisor_gain (dvd_mul_left (u*p) u) (pr.one_lt.trans_le
    (Nat.le_mul_of_pos_left _ (by omega : 0<u)))
    (by simpa using Nat.mul_lt_mul_of_pos_right ul dp)
  rw [←step,Nat.add_sub_cancel] at g
  calc
    _ ≤ B*(u*p)+B*(u*(u*p)) := Nat.add_le_add (Nat.mul_le_mul_right _ ub) le_rfl
    _ = B*(u*(u*p)+u*p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ g

def startAt (C B : ℕ) := C*(B^2)^10

lemma startAt.le {B : ℕ} (C : ℕ) (bp : 0<B) : C ≤ startAt C B :=
  Nat.le_mul_of_pos_right _ (by positivity : 0<(B^2)^10)

namespace PairBound

variable {C B : ℕ} (w : PairBound C) {x c : ℕ → ℕ} (s : Pattern x c)
  (small : ∀ i, c i ≤ B^2)
include w s small

theorem pair_growth (i : ℕ) (hi : startAt C B ≤ i) : x i+B*x i ≤ B*x (i+2) := by
  rcases s.split i with a|a
  · exact (a.gain (small i) (s.step i)).trans (Nat.mul_le_mul_left _ (s.inc.monotone (by omega)))
  rcases s.split (i+1) with b|b
  · exact (Nat.add_le_add (s.inc (Nat.lt_succ_self i)).le
      (Nat.mul_le_mul_left _ (s.inc (Nat.lt_succ_self i)).le)).trans
        (b.gain (small (i+1)) (s.step (i+1)))
  have u := w.gap s (Nat.lt_succ_self i) a b (fun k _ _ => small k)
  rw [show i+1-i=1 by omega,mul_one] at u
  exact False.elim (u.not_ge (hi.trans (s.inc.id_le _)))

lemma accumulate (i : ℕ) (hi : startAt C B ≤ i) (k : ℕ) :
    k*x i+B*x i ≤ B*x (i+2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := w.pair_growth s small (i+2*k) (by omega)
    have m := s.inc.monotone (show i ≤ i+2*k by omega)
    rw [Nat.succ_mul, Nat.mul_succ 2,←add_assoc i]
    omega

theorem doubling (bp : 0<B) (i : ℕ) (hi : startAt C B ≤ i) :
    2*x i ≤ x (i+2*B) := by
  apply le_of_mul_le_mul_left _ bp
  rw [←mul_assoc,mul_comm B 2,mul_assoc,two_mul]
  exact w.accumulate s small i hi B

theorem geometric (bp : 0<B) (k : ℕ) :
    C*2^k ≤ x (startAt C B+2*B*k) := by
  induction k with
  | zero =>
    rw [mul_zero,add_zero,pow_zero,mul_one]
    exact (startAt.le C bp).trans (s.inc.id_le _)
  | succ k ih =>
    rw [Nat.mul_succ,←add_assoc,pow_succ',mul_left_comm]
    exact (Nat.mul_le_mul_left 2 ih).trans (w.doubling s small bp _ (by omega))

end PairBound

def scale (B : ℕ) : ℕ := 80*B*(Nat.log 2 B+1)

theorem PairBound.spacing {C B : ℕ} (w : PairBound C) {x c : ℕ → ℕ}
    (s : Pattern x c) (small : ∀ i, c i ≤ B^2) (bp : 0<B) {i j : ℕ}
    (hi : 2*startAt C B ≤ i) (ij : i<j) (si : Strong (x i) (c i)) (sj : Strong (x j) (c j)) :
    i < scale B*(j-i) := by
  let k := (Nat.log 2 B+1)*(2*(10*(j-i)))
  have le : (B^2)^(10*(j-i)) ≤ 2^k := by
    rw [←pow_mul,show k=(Nat.log 2 B+1)*(2*(10*(j-i))) from rfl,pow_mul 2]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B).le _
  have low := w.geometric s small bp k
  have upper := w.gap s ij si sj (fun t _ _ => small t)
  have l : i < startAt C B + 2*B*k :=
    s.inc.lt_iff_lt.mp (upper.trans_le ((Nat.mul_le_mul_left C le).trans low))
  have e : scale B*(j-i)=2*(2*B*k) := by unfold scale k; ring
  omega

def cell (D i : ℕ) : ℕ × ℕ := (Nat.log 2 i,D*i/2^Nat.log 2 i)

lemma cell_mem {N D i : ℕ} (dp : 0<D) (ip : 0 < i) (u : i≤N) :
    cell D i ∈ range (Nat.log 2 N+1) ×ˢ Ico D (2*D) := by
  refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.log_mono_right (b:=2) u)),
    mem_Ico.mpr ⟨?_,?_⟩⟩
  · exact (Nat.le_div_iff_mul_le (by positivity : 0<2^Nat.log 2 i)).mpr
      (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ ip.ne'))
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0<2^Nat.log 2 i)).mpr
  have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1<2) i) dp
  rw [pow_succ',←mul_assoc,mul_comm D 2] at h
  exact h

lemma cell_ne {D i j : ℕ} (ip : 0 < i) (gap : i < D*(j-i)) :
    cell D i ≠ cell D j := by
  intro eq
  obtain ⟨u,v⟩ := Prod.mk.inj eq
  rw [←u] at v
  let L := 2^Nat.log 2 i
  have low : L ≤ i := Nat.pow_log_le_self _ ip.ne'
  have top := Nat.lt_mul_div_succ (D*j) (show 0<L by unfold L; positivity)
  change D*i/L=D*j/L at v
  rw [←v,Nat.mul_succ] at top
  have floor := Nat.mul_div_le (D*i) L
  rw [Nat.mul_sub] at gap
  omega

theorem card_log {N D : ℕ} (S : Finset ℕ) (dp : 0<D)
    (r : ∀ i ∈ S, 0 < i ∧ i≤N)
    (h : ∀ i ∈ S, ∀ j ∈ S, i<j → i < D*(j-i)) :
    S.card ≤ (Nat.log 2 N+1)*D := by
  have f : Set.MapsTo (cell D) (S : Set ℕ) ↑(range (Nat.log 2 N+1) ×ˢ Ico D (2*D)) :=
    fun i hi => cell_mem dp (r i hi).1 (r i hi).2
  have g : Set.InjOn (cell D) (S : Set ℕ) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with a|a|a
    · exact False.elim (cell_ne (r i hi).1 (h i hi j hj a) eq)
    · exact a
    exact False.elim (cell_ne (r j hj).1 (h j hj i hi a) eq.symm)
  have k := card_le_card_of_injOn _ f g
  rwa [card_product,card_range,Nat.card_Ico,show 2*D-D=D by omega] at k

def Equations (p e u : ℕ → ℕ) : Prop :=
  ∀ i, (p i).Prime ∧ p i % 12 = 1 ∧ (e i % 12 = 1 ∨ e i % 12 = 9) ∧
      Odd (u i) ∧ (p i).Coprime (u i) ∧ (1 < e i ∨ 1 < u i) ∧
      p (i+1) ^ e (i+1) * u (i+1)^2 + 1 =
        (∑ j ∈ Finset.range (e i+1), p i^j) * σ 1 (u i^2)

lemma proper {p u e : ℕ} (pr : p.Prime) (up : 0<u) (ep : 0<e)
    (v : 1<e ∨ 1<u) : p < p^e*u^2 := by
  rcases v with a|b
  · exact (show p < p^e by simpa using Nat.pow_lt_pow_right pr.one_lt a).trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos up 2))
  exact (Nat.le_self_pow ep.ne' p).trans_lt
    (by
      simpa using Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ b (by decide : (2:ℕ)≠0))
        (pow_pos pr.pos e))

def term (p e u : ℕ → ℕ) (i : ℕ) : ℕ := p i^e i*u i^2

namespace Equations
variable {p e u : ℕ → ℕ} (z : Equations p e u)
include z

lemma strong {i : ℕ} (one : e i ≠ 1) : Strong (term p e u i) (u i^2) := by
  obtain ⟨pr,r,ex,uo,cp,_,_⟩ := z i
  exact ⟨pow_pos uo.pos _,⟨u i,pow_two _⟩,p i,e i,pr,
    Nat.odd_iff.mpr (by omega),cp.symm.pow_left _,by omega,mul_comm ..⟩

theorem pattern : Pattern (term p e u) (fun i => u i^2) := by
  have st (i : ℕ) : term p e u (i+1)+1=σ 1 (term p e u i) := by
    obtain ⟨pr,_,_,_,cp,_,eq⟩ := z i
    unfold term
    rw [isMultiplicative_sigma.map_mul_of_coprime ((cp.pow_left _).pow_right 2),
      sigma_one_apply_prime_pow pr]
    exact eq
  refine ⟨?_,st,?_⟩
  · apply strictMono_nat_of_lt_succ
    intro i
    obtain ⟨pr,_,ex,uo,_,v,_⟩ := z i
    have ep : 0<e i := by omega
    have d : p i ∣ term p e u i := dvd_mul_of_dvd_left (dvd_pow_self _ ep.ne') _
    have g := divisor_gain d pr.one_lt (proper pr uo.pos ep v)
    rw [←st,Nat.add_sub_cancel] at g
    have pp := pr.pos
    omega
  intro i
  by_cases one : e i=1
  · obtain ⟨pr,_,_,uo,cp,v,_⟩ := z i
    have ul : 1<u i := by omega
    exact Or.inl ⟨uo.pow,⟨u i,pow_two _⟩,one_lt_pow₀ ul (by decide),p i,pr,cp.symm.pow_left _,
      by rw [term,one,pow_one,mul_comm]⟩
  exact Or.inr (z.strong one)

end Equations

theorem product_bound :
    ∃ C : ℕ, ∀ p e u : ℕ → ℕ, Equations p e u → ∀ i j : ℕ,
      i<j → e i≠1 → e j≠1 →
      p i^e i*u i^2 < C*(∏ r ∈ Ico i j, u r)^20 := by
  obtain ⟨C,_,w⟩ := pairs
  refine ⟨C,?_⟩
  intro p e u z i j ij si sj
  have a := w _ _ z.pattern i j ij (z.strong si) (z.strong sj)
  rwa [prod_pow,←pow_mul] at a

theorem logarithmic (B : ℕ) (bp : 0<B) :
    ∃ H : ℕ, 0<H ∧ ∀ p e u : ℕ → ℕ, Equations p e u → (∀ i, u i ≤ B) →
      (∀ i j : ℕ, H ≤ i → i<j → e i≠1 → e j≠1 → i < scale B*(j-i)) ∧
      ∀ N : ℕ, ((Ico H N).filter (fun i => e i≠1)).card ≤ (Nat.log 2 N+1)*scale B := by
  obtain ⟨C,cp,w⟩ := pairs
  let H := 2*startAt C B
  have hp : 0<H := by unfold H startAt; positivity
  refine ⟨H,hp,?_⟩
  intro p e u z bd
  have h (i j : ℕ) (hi : H ≤ i) (ij : i<j) (si : e i≠1) (sj : e j≠1) :
      i < scale B*(j-i) :=
    w.spacing z.pattern (fun k => Nat.pow_le_pow_left (bd k) _) bp hi ij (z.strong si) (z.strong sj)
  refine ⟨h,?_⟩
  intro N
  apply card_log _ (by unfold scale; positivity)
  · intro i hi
    obtain ⟨l,v⟩ := mem_Ico.mp (mem_filter.mp hi).1
    exact ⟨hp.trans_le l,v.le⟩
  intro i hi j hj ij
  exact h i j (mem_Ico.mp (mem_filter.mp hi).1).1 ij (mem_filter.mp hi).2 (mem_filter.mp hj).2

#print axioms interval_height
#print axioms product_bound
#print axioms logarithmic
end
end SigmaStretch
