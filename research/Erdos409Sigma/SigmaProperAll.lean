import SigmaDominant

/-! Constant blocks of simple prime terms in the sigma iteration. -/

-- Source: https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC

/-! Reducing all prime factors of the proper-divisor sum to a linear expression independent of the exponent. -/

namespace SigmaProper
open ArithmeticFunction Finset SigmaDominant
open scoped ArithmeticFunction.sigma
noncomputable section

variable {m p e c S T D R : ℕ}

structure Data (m p e S T D : ℕ) : Prop where
  rest : 3< m
  pr : p.Prime
  co : m.Coprime p
  total : T+m=S
  gain : 0< T
  unit : m.Coprime S
  pos : 0< D
  eq : D+m*p^e=S*σ 1 (p^e)
  same : ∀ r : ℕ, r.Prime → r ∣ D → m*p^e ≡ 1 [MOD r]

lemma Data.geom (h : Data m p e S T D) : σ 1 (p^e)*(p-1)+1=p^(e+1) := by
  rw [sigma_one_apply_prime_pow h.pr,geom_sum_mul_of_one_le h.pr.pos,
    Nat.sub_add_cancel (show 1≤ p^(e+1) from pow_pos h.pr.pos _)]

lemma Data.relation (h : Data m p e S T D) :
    (p-1)*D+S=(T*p+m)*p^e := by
  have gr := h.geom
  rw [pow_succ] at gr
  have kp : p-1+1=p := Nat.sub_add_cancel h.pr.pos
  suffices (p-1)*D+S+m*p^e*(p-1)=(T*p+m)*p^e+m*p^e*(p-1) from
    Nat.add_right_cancel this
  calc
    _ = (D+m*p^e)*(p-1)+S := by ring
    _ = S*(σ 1 (p^e)*(p-1)+1) := by rw [h.eq]; ring
    _ = _ := by
      rw [gr,← h.total]
      calc
        _ = T*p*p^e+m*p^e*p := by ring
        _ = T*p*p^e+m*p^e*(p-1+1) := by rw [kp]
        _ = _ := by ring

lemma Data.linear (h : Data m p e S T D) {r : ℕ} (pr : r.Prime) (dv : r ∣ D) :
    T*p ≡ m*(S-1) [MOD r] := by
  have t := h.relation
  have a := (ZMod.natCast_eq_natCast_iff ..).mpr (h.same r pr dv)
  have b := congrArg (Nat.cast : ℕ → ZMod r) t
  have l : 1≤ S := by have := h.total; have := h.gain; omega
  rw [Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr dv,mul_zero,zero_add] at b
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub l]
  push_cast at a b ⊢
  linear_combination -(m : ZMod r)*b - (T*p+m)*a

#print axioms Data.linear
end
end SigmaProper

/-! Bounding the support both uniformly in the exponent and independently of the prime when its exponent is two. -/

namespace SigmaProper
open ArithmeticFunction Finset SigmaDominant
open scoped ArithmeticFunction.sigma
noncomputable section

variable {m p e c S T D R : ℕ}

lemma Data.ne (h : Data m p e S T D) : T*p≠m*(S-1) := by
  intro eq
  have g := h.co.dvd_of_dvd_mul_right (show m ∣ T*p by rw [eq]; exact dvd_mul_right ..)
  have d : m ∣ S := h.total ▸ dvd_add g dvd_rfl
  have u := h.unit.gcd_eq_one
  rw [Nat.gcd_eq_left d] at u
  have := h.rest
  omega

lemma Data.support (h : Data m p e S T D) : ∃ R : ℕ, 0< R ∧ R≤ S^2*p ∧
    ∀ r : ℕ, r.Prime → r ∣ D → r ∣ R := by
  have tp := h.gain
  have hp := h.pr.pos
  have t := h.total
  have x : T*p≤ S^2*p :=
    Nat.mul_le_mul_right _ (le_trans (by omega : T≤ S) (Nat.le_self_pow (by decide) _))
  have y : m*(S-1)≤ S^2*p := by
    apply le_trans _ (Nat.le_mul_of_pos_right (S^2) hp)
    rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  rcases lt_or_gt_of_ne h.ne with lt|lt
  · exact ⟨_,Nat.sub_pos_of_lt lt,le_trans (Nat.sub_le ..) y,
      fun r pr dv => (Nat.modEq_iff_dvd' lt.le).mp (h.linear pr dv)⟩
  exact ⟨_,Nat.sub_pos_of_lt lt,le_trans (Nat.sub_le ..) x,
    fun r pr dv => (Nat.modEq_iff_dvd' lt.le).mp (h.linear pr dv).symm⟩

lemma Data.two (h : Data m p 2 S T D) : ∃ R : ℕ, 0< R ∧ R≤ S^5 ∧
    ∀ r : ℕ, r.Prime → r ∣ D → r ∣ R := by
  have mp := h.rest
  have t := h.total
  have g := h.gain
  have ha : T≤ m*(S-1) :=
    (show T≤ S-1 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have lt : T^2< m*(m*(S-1))^2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha _)
    (lt_mul_of_one_lt_left (pow_pos (g.trans_le ha) _) (by omega))
  have le : m*(m*(S-1))^2≤ S^5 := by
    rw [show S^5=S*(S*S)^2 by ring]
    gcongr <;> omega
  refine ⟨_,Nat.sub_pos_of_lt lt,(Nat.sub_le ..).trans le,?_⟩
  intro r pr dv
  apply (Nat.modEq_iff_dvd' lt.le).mp
  have v := h.same r pr dv
  have z := ((h.linear pr dv).pow 2).mul_left m
  rw [mul_pow,show m*(T^2*p^2)=T^2*(m*p^2) by ring] at z
  have w := v.symm.mul_left (T^2)
  rw [mul_one] at w
  exact w.trans z

#print axioms Data.support
#print axioms Data.two
end
end SigmaProper

/-! A symmetric abc estimate from the two supports and a nonzero difference. -/

namespace SigmaProper
open ArithmeticFunction Finset SigmaDominant
open scoped ArithmeticFunction.sigma
noncomputable section

lemma loose {A B X Y : ℕ} (first : ∀ r : ℕ, r.Prime → r ∣ X → r ∣ A)
    (last : ∀ r : ℕ, r.Prime → r ∣ Y → r ∣ B) (aa : 0< A) (bb : 0< B)
    (yp : 0< Y) (lt : Y< X) : Packet X (A*B*(X-Y)) := by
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



lemma both {A B X Y M : ℕ} (first : ∀ r : ℕ, r.Prime → r ∣ X → r ∣ A)
    (last : ∀ r : ℕ, r.Prime → r ∣ Y → r ∣ B) (aa : 0< A) (bb : 0< B)
    (xp : 0< X) (yp : 0< Y) (ne : X≠Y) (l : X≤ Y+M) (u : Y≤ X+M) :
    Packet X (A*B*M) := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · have t := loose last first bb aa xp lt
    rw [mul_comm B A] at t
    exact t.mono lt.le (Nat.mul_le_mul_left _ (by omega))
  exact (loose first last aa bb yp lt).mono le_rfl (Nat.mul_le_mul_left _ (by omega))

#print axioms both
end
end SigmaProper

/-! If the distinguished exponent is at least four, the remaining cofactor controls its entire power. -/

namespace SigmaProper
open ArithmeticFunction Finset SigmaDominant
open scoped ArithmeticFunction.sigma
noncomputable section

variable {m p e c S T D R : ℕ}

lemma Data.cost (h : Data m p e S T D) :
    Packet (p^(e+1)) (S^4*p^4) := by
  have pp := h.pr.pos
  have pq := h.pr.one_lt
  have g := h.gain
  have t := h.total
  have sp : 0< S := by omega
  obtain ⟨R,rp,rle,dr⟩ := h.support
  let A := T*p+m
  let Y := (p-1)*D
  let X := A*p^e
  have eq : Y+S=X := h.relation
  have yp : 0< Y := Nat.mul_pos (by omega) h.pos
  have lt : Y< X := by omega
  have last (r : ℕ) (pr : r.Prime) (dv : r ∣ Y) : r ∣ (p-1)*R :=
    pr.dvd_mul.mpr ((pr.dvd_mul.mp dv).imp_right (dr r pr))
  have pkt := general_packet (A:=A) (q:=R) (p:=p) (e:=e) (B:=p-1)
    (show X=A*p^e from rfl) last (by omega) pp rp yp lt
  apply pkt.mono
  · rw [pow_succ']
    apply Nat.mul_le_mul_right
    exact (Nat.le_mul_of_pos_left _ g).trans (Nat.le_add_right ..)
  have cap : A≤ S*p := by
    unfold A
    rw [← t,add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pp) _
  rw [show X-Y=S by omega]
  calc
    _ ≤ S*p*p*(p*(S^2*p))*S :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ cap)
        (Nat.mul_le_mul (Nat.sub_le ..) rle))
    _ = _ := by ring

theorem Data.high {K : ℕ} (h : Data m p e S T D) (abc : PowerBound 8 K) (he : 4≤ e) :
    p^e ≤ K*S^36 := by
  have b := packet_power abc h.cost
  apply le_of_mul_le_mul_right _ (pow_pos h.pr.pos 36)
  calc
    _ = p^(e+36) := (pow_add ..).symm
    _ ≤ p^((e+1)*8) := Nat.pow_le_pow_right h.pr.pos (by omega)
    _ = (p^(e+1))^8 := pow_mul ..
    _ ≤ _ := b
    _ = _ := by ring

#print axioms Data.cost
#print axioms Data.high
end
end SigmaProper

/-! Completing a quadratic with nonzero discriminant in the remaining case of exponent two. -/

namespace SigmaProper
open ArithmeticFunction Finset SigmaDominant
open scoped ArithmeticFunction.sigma
noncomputable section

variable {m p e c S T D R : ℕ}

lemma Data.quad (h : Data m p 2 S T D) : D=T*p^2+S*p+S := by
  have eq := h.eq
  have q : σ 1 (p^2)=1+p+p^2 := by
    rw [sigma_one_apply_prime_pow h.pr]
    simp [sum_range_succ]
  rw [q] at eq
  suffices D+m*p^2=T*p^2+S*p+S+m*p^2 from Nat.add_right_cancel this
  rw [eq,← h.total]
  ring

lemma Data.disc (h : Data m p 2 S T D) : (2*T*p+S)^2 ≠ 4*T*D := by
  have mt := h.total
  have g := h.gain
  have mp := h.rest
  have sp : 0< S := by omega
  intro eq
  rw [h.quad] at eq
  have bad : S*S=4*T*S := by linear_combination eq
  have b := Nat.eq_of_mul_eq_mul_right sp bad
  have w : m ∣ 3*S := by rw [show 3*S=4*m by omega]; exact dvd_mul_left ..
  have := Nat.le_of_dvd (by decide : 0<3) (h.unit.dvd_of_dvd_mul_right w)
  omega

theorem Data.square_cost (h : Data m p 2 S T D) :
    Packet (p^2) (48*S^9*p) := by
  have t := h.total
  have g := h.gain
  have sp : 0< S := by omega
  have pp := h.pr.pos
  have dp := h.pos
  obtain ⟨R,rp,rle,dr⟩ := h.two
  let A := 2*T*p+S
  let B := 4*T*R
  have sq (r : ℕ) (pr : r.Prime) (dv : r ∣ A^2) : r ∣ A := pr.dvd_of_dvd_pow dv
  have supp (r : ℕ) (pr : r.Prime) (dv : r ∣ 4*T*D) : r ∣ B :=
    pr.dvd_mul.mpr ((pr.dvd_mul.mp dv).imp_right (dr r pr))
  have ap : 0< A := by unfold A; positivity
  have bp : 0< B := by unfold B; positivity
  have eq : A^2+4*T*S=4*T*D+S^2 := by unfold A; rw [h.quad]; ring
  have ub : 4*T*S ≤ 4*S^2 := by
    rw [pow_two,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have pkt := both (M:=4*S^2) sq supp ap bp (pow_pos ap _) (by positivity) h.disc
    (by omega) (by omega)
  have tl : T≤ S := by omega
  have pa : p≤ A := (Nat.le_mul_of_pos_left _ (by positivity : 0<2*T)).trans (Nat.le_add_right ..)
  have ca : A≤3*S*p := by
    unfold A
    have ts := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 tl)
    have q := Nat.le_mul_of_pos_right S pp
    linarith
  have cb : B≤4*S*S^5 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 tl) rle
  apply pkt.mono (Nat.pow_le_pow_left pa 2)
  calc
    _ ≤ (3*S*p)*(4*S*S^5)*(4*S^2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul ca cb)
    _ = _ := by ring

theorem Data.square {K : ℕ} (h : Data m p 2 S T D) (abc : PowerBound 3 K) :
    p^2 ≤ K*48^4*S^36 := by
  have w := packet_power abc h.square_cost
  apply le_of_mul_le_mul_right _ (pow_pos h.pr.pos 4)
  calc
    _ = (p^2)^3 := by ring
    _ ≤ _ := w
    _ = _ := by ring

#print axioms Data.disc
#print axioms Data.square
end
end SigmaProper

/-! Local constraints impose coprimality and a nontrivial square cofactor. -/

namespace SigmaProper
open ArithmeticFunction Finset SigmaDominant
open scoped ArithmeticFunction.sigma
noncomputable section

variable {m p e c S T D R : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/262853
theorem sigma_sq_bound (u : ℕ) : σ 1 u ≤ u^2 := by
  have sub : u.divisors ⊆ Icc 1 u :=
    fun _ hp => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hp, Nat.divisor_le hp⟩
  have cnt := card_le_card sub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at cnt
  rw [sigma_one_apply, pow_two]
  have h := sum_le_card_nsmul u.divisors id u fun _ hp => Nat.divisor_le hp
  simpa only [id, smul_eq_mul] using le_trans h (show u.divisors.card • u ≤ u*u by
    simpa only [smul_eq_mul] using Nat.mul_le_mul_right u cnt)

theorem factor_square {a b : ℕ} (cop : a.Coprime b) (sq : IsSquare (a*b)) :
    IsSquare a := by
  obtain ⟨c, hc⟩ := sq
  have uni : IsUnit (gcd a b) := by
    change IsUnit (Nat.gcd a b)
    rw [cop.gcd_eq_one]
    exact isUnit_one
  obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow uni (hc.trans (pow_two c).symm)
  exact ⟨d, hd.trans (pow_two d)⟩
lemma growth (hc : 1< c) : c<σ 1 c := by
  have h : ({1,c} : Finset ℕ) ⊆ c.divisors := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
    rw [mem_singleton.mp h]
    exact Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩
  have t := sum_le_sum_of_subset_of_nonneg (f:=id) h (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa only [mem_singleton] using hc.ne),sum_singleton] at t
  rw [sigma_one_apply]
  exact lt_of_lt_of_le (by simp) t

structure Rule (c : ℕ) : Prop where
  gt : 1< c
  sq : IsSquare c
  cop : c.Coprime (σ 1 c-1)
  cover : ∀ q : ℕ, q.Prime → q ∣ σ 1 c-c → q ∣ σ 1 c-1

lemma Rule.unit (h : Rule c) : c.Coprime (σ 1 c) := by
  apply Nat.coprime_of_dvd
  intro q pr dv ds
  have w := h.cover q pr (Nat.dvd_sub ds dv)
  exact pr.not_dvd_one (h.cop.gcd_eq_one ▸ Nat.dvd_gcd dv w : q ∣ 1)

lemma Rule.four (h : Rule (m*p^e)) (pr : p.Prime) (co : m.Coprime p) (ep : 0< e) :
    3< m := by
  have g := h.gt
  obtain ⟨a,v⟩ := factor_square (co.pow_right e) h.sq
  by_cases ma : m=1
  · have t := h.cop
    rw [ma,one_mul,sigma_one_apply_prime_pow pr,Finset.sum_range_succ',
      pow_zero,Nat.add_sub_cancel] at t
    have z : p ∣ ∑ i ∈ range e,p^(i+1) :=
      dvd_sum (fun i _ => dvd_pow_self _ (Nat.succ_ne_zero i))
    exact (pr.not_dvd_one (t.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p ep.ne') z :
      p ∣ 1)).elim
  have mp : 0< m := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt g)
  have la : 2≤ a := by
    by_contra! low
    interval_cases a <;> simp_all
  rw [v]
  exact lt_of_lt_of_le (by decide : 3<2*2) (Nat.mul_le_mul la la)

lemma Rule.even (h : Rule (m*p^e)) (pr : p.Prime) (co : m.Coprime p) : Even e := by
  obtain ⟨a,v⟩ := h.sq
  have eq : (m*p^e).factorization p=e := by
    rw [Nat.factorization_mul_apply_of_coprime (co.pow_right e),
      Nat.factorization_eq_zero_of_not_dvd (pr.coprime_iff_not_dvd.mp co.symm),
      Nat.factorization_pow_self pr,zero_add]
  rw [← eq,v,← pow_two,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact even_two.mul_right _

#print axioms growth
#print axioms Rule.four
#print axioms Rule.even
end
end SigmaProper

/-! Uniform polynomial bounds on every primary factor of a square passing the constant-block tests. -/

namespace SigmaProper
open ArithmeticFunction Finset SigmaDominant
open scoped ArithmeticFunction.sigma
noncomputable section

variable {m p e c S T D R : ℕ}

lemma Rule.data (h : Rule (m*p^e)) (pr : p.Prime) (co : m.Coprime p) (ep : 0< e) :
    Data m p e (σ 1 m) (σ 1 m-m) (σ 1 (m*p^e)-m*p^e) := by
  have mp := h.four pr co ep
  have ms := growth (by omega : 1< m)
  have up := growth h.gt
  have mu : σ 1 (m*p^e)=σ 1 m*σ 1 (p^e) :=
    isMultiplicative_sigma.map_mul_of_coprime (co.pow_right e)
  have st : m.Coprime (σ 1 m) :=
    (h.unit.coprime_dvd_left (dvd_mul_right ..)).coprime_dvd_right
      (by rw [mu]; exact dvd_mul_right ..)
  refine ⟨mp,pr,co,Nat.sub_add_cancel ms.le,Nat.sub_pos_of_lt ms,st,Nat.sub_pos_of_lt up,
    (Nat.sub_add_cancel up.le).trans mu,?_⟩
  intro r rp d
  have q := (Nat.modEq_iff_dvd' (h.gt.trans up).le).mpr (h.cover r rp d)
  exact ((Nat.modEq_iff_dvd' up.le).mpr d).trans q.symm

theorem primary : ∃ K : ℕ, 0< K ∧ ∀ m p e : ℕ, Rule (m*p^e) →
    p.Prime → m.Coprime p → 0< e → p^e ≤ K*m^72 := by
  obtain ⟨U,au⟩ := power_bound (d:=3) (by decide)
  obtain ⟨V,av⟩ := power_bound (d:=8) (by decide)
  let K := U*48^4+V+1
  refine ⟨K,Nat.succ_pos _,?_⟩
  intro m p e h pr co ep
  have d := h.data pr co ep
  have t : p^e ≤ K*(σ 1 m)^36 := by
    by_cases eq : e=2
    · subst e
      exact (d.square au).trans (Nat.mul_le_mul_right _ (by unfold K; omega))
    have v := h.even pr co
    obtain ⟨u,hu⟩ := v
    exact (d.high av (by omega)).trans (Nat.mul_le_mul_right _ (by unfold K; omega))
  apply t.trans
  rw [show m^72=(m^2)^36 from pow_mul m 2 36]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (sigma_sq_bound m) _)

#print axioms Rule.data
#print axioms primary
end
end SigmaProper

/-! A nonzero translation on a prime field forces a zero during a block of length q. -/

namespace SigmaTranslate
open Finset
noncomputable section

variable {c s m n u d i j a b p q k : ℕ}

lemma translated (hq : q.Prime) (y : ℕ → ZMod q) (D : ZMod q) (nz : D ≠ 0)
    (step : ∀ i : ℕ, i+1<q → y (i+1)=y i+D) : ∃ i<q, y i=0 := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have ev (i : ℕ) (hi : i<q) : y i=y 0+i*D := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [step i hi,ih (by omega),Nat.cast_succ]
      ring
  let z := -y 0 / D
  refine ⟨z.val,z.val_lt,?_⟩
  rw [ev _ z.val_lt,ZMod.natCast_zmod_val]
  unfold z
  rw [div_mul_cancel₀ _ nz,add_neg_cancel]

theorem hit (hc : 1<c) (hs : c<s) (hq : q.Prime) (hd : q ∣ s-c) (hn : ¬ q ∣ c-1)
    (v : ℕ → ℕ) (step : ∀ i : ℕ, i+1<q → c*v (i+1)+1 ≡ s*(v i+1) [MOD q]) :
    ∃ i<q, q ∣ v i := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have sc : (s : ZMod q) = c := by
    have t := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    rw [Nat.cast_sub hs.le] at t
    exact sub_eq_zero.mp t
  have ne : (c : ZMod q)-1 ≠ 0 := by
    intro t
    apply hn
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    rw [Nat.cast_sub hc.le,Nat.cast_one,t]
  have mv (i : ℕ) (hi : i+1<q) :
      (c : ZMod q)*v (i+1)=c*v i+((c : ZMod q)-1) := by
    have e := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (step i hi)
    push_cast at e
    rw [sc] at e
    linear_combination e
  have cp : (c : ZMod q) ≠ 0 := by
    intro g
    have t := mv 0 hq.one_lt
    simp [g] at t
  obtain ⟨i,hi,t⟩ := translated hq (fun i => (c : ZMod q)*v i) _ ne mv
  exact ⟨i,hi,(ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp t).resolve_left cp)⟩

theorem escape (hc : 1<c) (hs : c<s) (hq : q.Prime) (hd : q ∣ s-c) (hn : ¬ q ∣ c-1)
    (v : ℕ → ℕ) (pr : ∀ i<q, (v i).Prime) (big : ∀ i<q, q<v i)
    (step : ∀ i : ℕ, i+1<q → c*v (i+1)+1=s*(v i+1)) : False := by
  obtain ⟨i,hi,dv⟩ := hit hc hs hq hd hn v (fun i h => by rw [step i h])
  exact (big i hi).ne ((Nat.prime_dvd_prime_iff_eq hq (pr i hi)).mp dv)

#print axioms escape

end
end SigmaTranslate

/-! Gluing compatible unit prescriptions at prime powers and lifting the result to large primes. -/

namespace SigmaTranslate
open Finset
noncomputable section

variable {c s m n u d i j a b p q k : ℕ}

theorem from_powers
    (t : ∀ q k, Nat.Prime q → q^k ∣ m → a ≡ b [MOD q^k]) : a ≡ b [MOD m] := by
  rcases le_total a b with h|h
  · exact (Nat.modEq_iff_dvd' h).mpr ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
      fun q k pr dv => (Nat.modEq_iff_dvd' h).mp (t q k pr dv))
  exact ((Nat.modEq_iff_dvd' h).mpr ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    fun q k pr dv => (Nat.modEq_iff_dvd' h).mp (t q k pr dv).symm)).symm

theorem power_side (h : a.Coprime b) (pr : q.Prime) (dv : q^k ∣ a*b) :
    q^k ∣ a ∨ q^k ∣ b := by
  by_cases z : q ∣ a
  · have t := pr.coprime_iff_not_dvd.mpr (fun d => pr.not_dvd_one
      (h.gcd_eq_one ▸ (Nat.dvd_gcd z d) : q ∣ 1))
    exact .inl ((t.pow_left k).dvd_of_dvd_mul_right dv)
  exact .inr (((pr.coprime_iff_not_dvd.mpr z).pow_left k).dvd_of_dvd_mul_left dv)

variable {P : ℕ → ℕ → ℕ → Prop}

def Fits (P : ℕ → ℕ → ℕ → Prop) (m x : ℕ) :=
  ∀ q k : ℕ, q.Prime → q^k ∣ m → P q (q^k) x

theorem crt_unit
    (easy : ∀ q x, P q 1 x)
    (compatible : ∀ q m n x y : ℕ, m ∣ n → x ≡ y [MOD n] → P q n y → P q m x)
    (source : ∀ q k : ℕ, q.Prime → ∃ x : ℕ, x.Coprime (q^k) ∧ P q (q^k) x)
    (m : ℕ) : 0< m → ∃ x : ℕ, x.Coprime m ∧ Fits P m x := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => intro hm; omega
  | prime_pow p n hp =>
    intro _
    obtain ⟨x,hx,f⟩ := source p n hp
    refine ⟨x,hx,?_⟩
    intro q k pr dv
    by_cases z : k=0
    · rw [z,pow_zero]; exact easy _ _
    have eq := (Nat.prime_dvd_prime_iff_eq pr hp).mp
      (pr.dvd_of_dvd_pow ((dvd_pow_self q z).trans dv))
    subst q
    exact compatible _ _ _ _ _ dv (Nat.ModEq.refl _) f
  | coprime a b ha hb co ia ib =>
    intro _
    obtain ⟨x,hx,f⟩ := ia (by omega)
    obtain ⟨y,hy,g⟩ := ib (by omega)
    obtain ⟨z,h1,h2⟩ := Nat.chineseRemainder co x y
    have hz : z.Coprime (a*b) := Nat.coprime_mul_iff_right.mpr
      ⟨h1.gcd_eq.trans hx,h2.gcd_eq.trans hy⟩
    refine ⟨z,hz,?_⟩
    intro q k pr dv
    rcases power_side co pr dv with d|d
    · exact compatible _ _ _ _ _ dvd_rfl (h1.of_dvd d) (f q k pr d)
    exact compatible _ _ _ _ _ dvd_rfl (h2.of_dvd d) (g q k pr d)

theorem large_prime
    (easy : ∀ q x, P q 1 x)
    (compatible : ∀ q m n x y : ℕ, m ∣ n → x ≡ y [MOD n] → P q n y → P q m x)
    (source : ∀ q k : ℕ, q.Prime → ∃ x : ℕ, x.Coprime (q^k) ∧ P q (q^k) x)
    (hm : 0< m) (B : ℕ) : ∃ v>B, Nat.Prime v ∧ Fits P m v := by
  obtain ⟨x,hx,f⟩ := crt_unit easy compatible source m hm
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨p,hp,pr,e⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime ..).mpr hx) B
  have v := (ZMod.natCast_eq_natCast_iff ..).mp e
  exact ⟨p,hp,pr,fun q k h d => compatible _ _ _ _ _ dvd_rfl (v.of_dvd d) (f _ _ h d)⟩

#print axioms large_prime

end
end SigmaTranslate

/-! Two compatible systems of local solutions for a constant cofactor. -/

namespace SigmaTranslate
open Finset
noncomputable section

variable {c s m n u d i j a b p q k : ℕ}

structure Eligible (c s : ℕ) : Prop where
  gt : 1< c
  inc : c< s
  cop : c.Coprime (s-1)
  base : c+1 ≡ s*2 [MOD 12]
  cover : ∀ q : ℕ, q.Prime → q ∣ s-c → q ∣ s-1

def num (c s : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => s*num c s i+(s-1)*c^i

def phase (c s i q m x : ℕ) :=
  if q ∣ s-1 then c^i*x ≡ num c s i [MOD m] else (s-c)*x+(s-1) ≡ 0 [MOD m]

lemma num_one (hs : 1< s) (h : q ∣ s-1) (i : ℕ) : num c s i ≡ 1 [MOD q] := by
  have sa := ((Nat.modEq_iff_dvd' hs.le).mpr h).symm
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    rw [num]
    simpa only [one_mul,zero_mul,add_zero] using
      ((sa.mul ih).add ((Nat.modEq_zero_iff_dvd.mpr h).mul_right (c^i)))

lemma phase_down (c s i q m n x y : ℕ) (dv : m ∣ n) (e : x ≡ y [MOD n])
    (h : phase c s i q n y) : phase c s i q m x := by
  unfold phase at *
  by_cases d : q ∣ s-1
  · simp only [d, ↓reduceIte] at h ⊢
    exact ((e.mul_left _).trans h).of_dvd dv
  simp only [d, ↓reduceIte] at h ⊢
  exact (((e.mul_left _).add_right _).trans h).of_dvd dv

lemma unit_solve (hm : 0< m) {z : ZMod m} (u : a.Coprime m) (v : IsUnit z) :
    ∃ x : ℕ, x.Coprime m ∧ (a : ZMod m)*x=z := by
  have : NeZero m := ⟨hm.ne'⟩
  have au := (ZMod.isUnit_iff_coprime ..).mpr u
  let y := (a : ZMod m)⁻¹*z
  have yu : IsUnit y := by
    have inv : IsUnit (a : ZMod m)⁻¹ := by
      have f := ZMod.mul_inv_of_unit _ au
      exact ⟨⟨_,a,(mul_comm _ _).trans f,f⟩,rfl⟩
    exact inv.mul v
  refine ⟨y.val,?_,?_⟩
  · rwa [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
  rw [ZMod.natCast_zmod_val]
  unfold y
  rw [←mul_assoc,ZMod.mul_inv_of_unit _ au,one_mul]

lemma supply (E : Eligible c s) (i q k : ℕ) (pr : q.Prime) :
    ∃ x : ℕ, x.Coprime (q^k) ∧ phase c s i q (q^k) x := by
  have sp := E.gt.trans E.inc
  have pp := pow_pos pr.pos k
  by_cases d : q ∣ s-1
  · have h := E.cop.coprime_dvd_right d
    have u : (num c s i).Coprime q := by
      rw [Nat.Coprime,(num_one sp d i).gcd_eq,Nat.gcd_one_left]
    obtain ⟨x,hx,z⟩ := unit_solve pp ((h.pow_left i).pow_right k)
      ((ZMod.isUnit_iff_coprime ..).mpr (u.pow_right k))
    refine ⟨x,hx,?_⟩
    simp only [phase,d, ↓reduceIte]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul,z]
  have u := (pr.coprime_iff_not_dvd.mpr d).symm
  have w := (pr.coprime_iff_not_dvd.mpr (mt (E.cover q pr) d)).symm
  obtain ⟨x,hx,z⟩ := unit_solve pp (w.pow_right k)
    ((ZMod.isUnit_iff_coprime ..).mpr (u.pow_right k)).neg
  refine ⟨x,hx,?_⟩
  simp only [phase,d, ↓reduceIte]
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_add,Nat.cast_mul,z,neg_add_cancel,Nat.cast_zero]

#print axioms supply

end
end SigmaTranslate

/-! The local solutions have the required residue modulo twelve and satisfy each prescribed transition. -/

namespace SigmaTranslate
open Finset
noncomputable section

variable {c s m n u d i j a b p q k : ℕ}

lemma base_phase (E : Eligible c s) (pr : q.Prime) (d : q^k ∣ 12)
    (v : phase c s i q (q^k) a) : a ≡ 1 [MOD q^k] := by
  have lo := E.gt.trans E.inc
  have t := E.base.of_dvd d
  have base : c ≡ s+(s-1) [MOD q^k] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n:=q^k) 1)
    rw [show s+(s-1)+1=s*2 by omega]
    exact t
  by_cases h : q ∣ s-1
  · simp only [phase,h, ↓reduceIte] at v
    have val (l : ℕ) : c^l ≡ num c s l [MOD q^k] := by
      induction l with
      | zero => rw [pow_zero,num]
      | succ l ih =>
        rw [num,pow_succ']
        have w := base.mul_right (c^l)
        rw [add_mul] at w
        exact w.trans ((ih.mul_left s).add_right _)
    have u := (((E.cop.coprime_dvd_right h).symm.pow_left k).pow_right i)
    apply Nat.ModEq.cancel_left_of_coprime u
    rw [mul_one]
    exact v.trans (val i).symm
  simp only [phase,h, ↓reduceIte] at v
  have u := (pr.coprime_iff_not_dvd.mpr (mt (E.cover q pr) h)).pow_left k
  apply Nat.ModEq.cancel_left_of_coprime u
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n:=q^k) (s-1))
  apply v.trans
  rw [mul_one]
  apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (n:=q^k) c)
  have sc := E.inc
  rw [add_zero,show c+(s-c+(s-1))=s+(s-1) by omega]
  exact base

lemma trans_phase (E : Eligible c s) (pr : q.Prime) (v : phase c s i q (q^k) a)
    (w : phase c s (i+1) q (q^k) b) : c*b+1 ≡ s*(a+1) [MOD q^k] := by
  have lo := E.gt.trans E.inc
  have sc := E.inc
  rw [show s*(a+1)=s*a+(s-1)+1 by rw [mul_add,mul_one]; omega]
  apply Nat.ModEq.add_right
  by_cases h : q ∣ s-1
  · simp only [phase,h, ↓reduceIte] at v w
    have u := ((E.cop.coprime_dvd_right h).symm.pow_left k).pow_right i
    apply Nat.ModEq.cancel_left_of_coprime u
    rw [pow_succ,mul_assoc,num] at w
    apply w.trans
    rw [show c^i*(s*a+(s-1))=s*(c^i*a)+(s-1)*c^i by ring]
    exact (v.symm.mul_left _).add_right _
  simp only [phase,h, ↓reduceIte] at v w
  have u := (pr.coprime_iff_not_dvd.mpr (mt (E.cover q pr) h)).pow_left k
  have z : b ≡ a [MOD q^k] := Nat.ModEq.cancel_left_of_coprime u
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (w.trans v.symm))
  apply (z.mul_left c).trans
  have r := v.symm.add_left (c*a)
  rw [add_zero,← add_assoc,← add_mul,Nat.add_sub_of_le sc.le] at r
  exact r

#print axioms base_phase
#print axioms trans_phase

end
end SigmaTranslate

/-! Prime steps with independently prescribed positive moduli and size lower bounds. -/

namespace SigmaTranslate
open Finset
noncomputable section

variable {c s m n u d i j a b p q k : ℕ}

def Simulates (c s : ℕ) := ∀ M B : ℕ → ℕ, (∀ i, 0< M i) →
  ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ i, (v i).Prime ∧ B i< v i ∧ v i%12=1 ∧
    c*v (i+1)+1 ≡ s*(v i+1) [MOD M i]

lemma supply_at (E : Eligible c s) (i B : ℕ) (hm : 0< m) :
    ∃ a> B, Nat.Prime a ∧ Fits (phase c s i) m a := by
  apply large_prime _ (phase_down c s i) (supply E i) hm
  intro q x
  unfold phase
  split <;> simp [Nat.ModEq,Nat.mod_one]

theorem simulate (E : Eligible c s) : Simulates c s := by
  intro M B pos
  let D (i : ℕ) := 12*M (i-1)*M i
  have dp (i : ℕ) : 0< D i := Nat.mul_pos (Nat.mul_pos (by decide) (pos _)) (pos _)
  choose f big prime fit using fun i b : ℕ => supply_at E i b (dp i)
  let v : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) (f 0 (B 0))
    (fun i u => f (i+1) (max u (B (i+1))))
  have step (i : ℕ) : v (i+1)=f (i+1) (max (v i) (B (i+1))) := rfl
  have spec (i : ℕ) : (v i).Prime ∧ B i< v i ∧ Fits (phase c s i) (D i) (v i) := by
    cases i with
    | zero => exact ⟨prime _ _,big _ _,fit _ _⟩
    | succ i =>
      rw [step]
      exact ⟨prime _ _,(le_max_right _ _).trans_lt (big _ _),fit _ _⟩
  refine ⟨v,strictMono_nat_of_lt_succ (fun i => ?_),fun i => ⟨(spec i).1,(spec i).2.1,?_,?_⟩⟩
  · rw [step]
    exact (le_max_left _ _).trans_lt (big _ _)
  · have d : 12 ∣ D i := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    change v i ≡ 1 [MOD 12]
    exact from_powers fun q k pr h => base_phase E pr h ((spec i).2.2 q k pr (h.trans d))
  apply from_powers
  intro q k pr h
  have d : M i ∣ D i := dvd_mul_left ..
  have e : M i ∣ D (i+1) := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  exact trans_phase E pr ((spec i).2.2 _ _ pr (h.trans d))
    ((spec (i+1)).2.2 _ _ pr (h.trans e))

#print axioms simulate

end
end SigmaTranslate

/-! The exact congruence criterion and a uniform cutoff for long constant blocks. -/

namespace SigmaTranslate
open Finset
noncomputable section

variable {c s m n u d i j a b p q k : ℕ}

theorem cop_at (hc : 1< c) (hs : c< s) (pr : q.Prime) (d : q ∣ c)
    (hp : p.Prime) (h : q< p) (t : c*a+1 ≡ s*(p+1) [MOD q]) : ¬ q ∣ s-1 := by
  intro e
  have sc := ((Nat.modEq_iff_dvd' (hc.trans hs).le).mpr e).symm
  have t1 := ((Nat.modEq_zero_iff_dvd.mpr d).mul_right a).add_right 1
  have t2 := t1.symm.trans (t.trans (sc.mul_right (p+1)))
  rw [zero_mul,one_mul] at t2
  exact h.ne ((Nat.prime_dvd_prime_iff_eq pr hp).mp
    (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) t2.symm)))

theorem base_at (ha : a%12=1) (hb : b%12=1) (t : c*b+1 ≡ s*(a+1) [MOD 12]) :
    c+1 ≡ s*2 [MOD 12] := by
  have e : b ≡ 1 [MOD 12] := hb
  have f : a ≡ 1 [MOD 12] := ha
  have r := ((e.mul_left c).add_right 1).symm.trans (t.trans ((f.add_right 1).mul_left s))
  rw [mul_one] at r
  exact r

theorem cover_at (hc : 1< c) (hs : c< s) (pr : q.Prime) (dv : q ∣ s-c)
    (v : ℕ → ℕ) (ok : ∀ i< q, (v i).Prime ∧ q< v i)
    (steps : ∀ i : ℕ, i+1< q → c*v (i+1)+1 ≡ s*(v i+1) [MOD q]) : q ∣ s-1 := by
  by_contra n
  have hn : ¬ q ∣ c-1 := by
    intro e
    apply n
    rw [show s-1=(s-c)+(c-1) by omega]
    exact dvd_add dv e
  obtain ⟨i,h,d⟩ := hit hc hs pr dv hn v steps
  exact (ok i h).2.ne ((Nat.prime_dvd_prime_iff_eq pr (ok i h).1).mp d)

theorem criterion (hc : 1< c) (hs : c< s) : Simulates c s ↔ Eligible c s := by
  refine ⟨fun f => ⟨hc,hs,?_,?_,?_⟩,simulate⟩
  · apply Nat.coprime_of_dvd
    intro q pr dv
    obtain ⟨v,_,h⟩ := f (fun _ => q) (fun _ => q) (fun _ => pr.pos)
    exact cop_at hc hs pr dv (h 0).1 (h 0).2.1 (h 0).2.2.2
  · obtain ⟨v,_,h⟩ := f (fun _ => 12) (fun _ => 0) (fun _ => by decide)
    exact base_at (h 0).2.2.1 (h 1).2.2.1 (h 0).2.2.2
  intro q pr dv
  obtain ⟨v,_,h⟩ := f (fun _ => q) (fun _ => q) (fun _ => pr.pos)
  exact cover_at hc hs pr dv v (fun i _ => ⟨(h i).1,(h i).2.1⟩) (fun i _ => (h i).2.2.2)

#print axioms criterion

end
end SigmaTranslate

/-! A single long block of prime terms suffices for the variable-modulus simulation. -/

namespace SigmaTranslate
open Finset
noncomputable section

variable {c s m n u d i j a b p q k : ℕ}

lemma exact_mod {x y : ℕ} (t : x=y) (m : ℕ) : x ≡ y [MOD m] :=
  congrArg (fun u => u%m) t

theorem block (hc : 1< c) (hs : c< s) (v : ℕ → ℕ)
    (ok : ∀ i< s, (v i).Prime ∧ s< v i ∧ v i%12=1)
    (edge : ∀ i, i+1< s → c*v (i+1)+1=s*(v i+1)) : Simulates c s := by
  have lo := hc.trans hs
  have sp : 0< s := by omega
  have t := edge 0 lo
  apply (criterion hc hs).mpr
  refine ⟨hc,hs,?_,base_at (ok 0 sp).2.2 (ok 1 lo).2.2 (exact_mod t _),?_⟩
  · apply Nat.coprime_of_dvd
    intro q pr dv
    exact cop_at hc hs pr dv (ok 0 sp).1
      (((Nat.le_of_dvd (by omega) dv).trans hs.le).trans_lt (ok 0 sp).2.1) (exact_mod t _)
  intro q pr dv
  have sm : q≤ s := (Nat.le_of_dvd (by omega) dv).trans (Nat.sub_le ..)
  exact cover_at hc hs pr dv v
    (fun i hi => ⟨(ok i (hi.trans_le sm)).1,sm.trans_lt (ok i (hi.trans_le sm)).2.1⟩)
    (fun i hi => exact_mod (edge i (hi.trans_le sm)) _)

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem sigma_block (hc : 1< c) (v : ℕ → ℕ) (hs : c<σ 1 c)
    (ok : ∀ i<σ 1 c, (v i).Prime ∧ σ 1 c< v i ∧ v i%12=1)
    (edge : ∀ i, i+1<σ 1 c → c*v (i+1)+1=σ 1 (c*v i)) : Simulates c (σ 1 c) := by
  apply block hc hs v ok
  intro i hi
  obtain ⟨pr,h,_⟩ := ok i (by omega)
  have co := pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (hs.trans h))
  have e : σ 1 (v i)=v i+1 := by
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) pr
  rw [edge i hi,isMultiplicative_sigma.map_mul_of_coprime co.symm,e]

#print axioms block
#print axioms sigma_block

end
end SigmaTranslate

/-! A long constant run of simple terms excludes a disproportionately large prime power in its square cofactor. -/

namespace SigmaProper
open ArithmeticFunction Finset SigmaDominant
open scoped ArithmeticFunction.sigma
noncomputable section

variable {m p e c S T D R : ℕ}

open SigmaTranslate

theorem barrier :
    ∃ K : ℕ, 0< K ∧ ∀ c : ℕ, 1< c → IsSquare c →
    ∀ v : ℕ → ℕ, (∀ i<σ 1 c, (v i).Prime ∧ σ 1 c< v i ∧ v i%12=1) →
      (∀ i, i+1<σ 1 c → c*v (i+1)+1=σ 1 (c*v i)) →
      Simulates c (σ 1 c) ∧
      ∀ m p e : ℕ, c=m*p^e → p.Prime → m.Coprime p → 0< e → p^e≤ K*m^72 := by
  obtain ⟨K,hK,t⟩ := primary
  refine ⟨K,hK,?_⟩
  intro c hc sq v ok edge
  have u := sigma_block hc v (growth hc) ok edge
  have z := (criterion hc (growth hc)).mp u
  refine ⟨u,?_⟩
  intro m p e eq pr co ep
  exact t m p e (eq ▸ (show Rule c from ⟨hc,sq,z.cop,z.cover⟩)) pr co ep

theorem no_long :
    ∃ K : ℕ, 0< K ∧ ∀ c : ℕ, 1< c → IsSquare c →
    ∀ m p e : ℕ, c=m*p^e → p.Prime → m.Coprime p → 0< e → K*m^72< p^e →
    ∀ v : ℕ → ℕ, (∀ i<σ 1 c, (v i).Prime ∧ σ 1 c< v i ∧ v i%12=1) →
      ∃ i, i+1<σ 1 c ∧ c*v (i+1)+1≠σ 1 (c*v i) := by
  obtain ⟨K,hK,t⟩ := barrier
  refine ⟨K,hK,?_⟩
  intro c hc sq m p e eq pr co ep big v ok
  by_contra! bad
  exact big.not_ge ((t c hc sq v ok bad).2 m p e eq pr co ep)

#print axioms barrier
#print axioms no_long
end
end SigmaProper
