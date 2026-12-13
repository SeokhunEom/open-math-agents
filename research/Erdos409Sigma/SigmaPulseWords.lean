import SigmaStretchAll

/-! Power gaps and the aperiodicity of all cofactor sequences in the odd nonsquare branch. -/

-- Source: https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC

/-! Bounds on affine maps with bounded positive multipliers. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

def depth (D : ℕ) := (D^2 + 1)

theorem bern {c s : ℕ} (cs : c<s) (k : ℕ) : (c+k)*c^k ≤ c*s^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ c,pow_succ s,← mul_assoc c (s^k)]
    refine le_trans ?_ (Nat.mul_le_mul_right s ih)
    calc
      _ = ((c+k+1)*c)*c^k := by ring
      _ ≤ ((c+k)*(c+1))*c^k := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ ((c+k)*s)*c^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cs)
      _ = _ := by ring

theorem ratio {c s D : ℕ} (cp : 0<c) (cs : c<s) (sd : s≤D) :
    s*c^(depth D) ≤ s^(depth D) := by
  have h : s*c ≤ c+depth D := by
    have : s*c≤D*D := Nat.mul_le_mul sd (cs.le.trans sd)
    unfold depth
    rw [sq]
    omega
  apply le_of_mul_le_mul_left _ cp
  exact calc
    c*(s*c^(depth D)) = s*c*c^(depth D) := by ac_rfl
    _ ≤ (c+depth D)*c^(depth D) := Nat.mul_le_mul_right _ h
    _ ≤ _ := bern cs _

lemma one_cover (D : ℕ) : Covers D 1 := by
  intro r pr h
  exact (pr.not_dvd_one h).elim

lemma times_cover {D x y : ℕ} (w : Covers (Nat.factorial D) x)
    (yp : 0<y) (yd : y≤D) : Covers (Nat.factorial D) (x*y) := by
  intro r pr h
  rcases pr.dvd_mul.mp h with v|v
  · exact w _ pr v
  exact v.trans (Nat.dvd_factorial yp yd)

structure Linear (D M Q Z : ℕ) : Prop where
  mp : 0<M
  odd : Odd Q
  mq : M≤Q
  cm : Covers (Nat.factorial D) M
  cq : Covers (Nat.factorial D) Q
  speed : Q*M^(depth D) ≤ Q^(depth D)
  cost : Z+D^2*M ≤ D^2*Q

lemma origin (D : ℕ) : Linear D 1 1 0 := by
  exact ⟨by decide,odd_one,le_rfl,one_cover _,one_cover _,by simp,by simp⟩

#print axioms ratio
#print axioms origin
end
end SigmaPulse

/-! Growth and displacement estimates independent of the number of steps. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

variable {D M Q Z : ℕ}

lemma add_cost {c s : ℕ} (h : Linear D M Q Z) (cs : c<s) (sd : s≤D) :
    s*Z+M*c*(s-1)+D^2*(M*c) ≤ D^2*(Q*s) := by
  have t : c*(s-1) ≤ D^2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  calc
    _ = s*Z+M*(c*(s-1))+D^2*(M*c) := by ring
    _ ≤ s*Z+M*D^2+D^2*(M*c) := by gcongr
    _ = s*Z+D^2*M*(c+1) := by ring
    _ ≤ s*Z+D^2*M*s := Nat.add_le_add_left (Nat.mul_le_mul_left _ cs) _
    _ = (Z+D^2*M)*s := by ring
    _ ≤ D^2*Q*s := Nat.mul_le_mul_right s h.cost
    _ = _ := by ring

lemma Linear.next {c s : ℕ} (h : Linear D M Q Z) (cp : 0<c)
    (cs : c<s) (sd : s≤D) (so : Odd s) :
    Linear D (M*c) (Q*s) (s*Z+M*c*(s-1)) := by
  refine ⟨Nat.mul_pos h.mp cp,h.odd.mul so,Nat.mul_le_mul h.mq cs.le,
    times_cover h.cm cp (cs.le.trans sd),times_cover h.cq so.pos sd,?_,add_cost h cs sd⟩
  rw [mul_pow,mul_pow Q]
  exact calc
    _ = Q*M^depth D*(s*c^depth D) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul h.speed (ratio cp cs sd)

lemma Linear.estimate {y Y : ℕ} (h : Linear D M Q Z) (yp : 0<y)
    (eqn : Q*y+Z=M*Y) : Q ≤ Y^depth D := by
  have t : Q≤M*Y := by
    rw [← eqn]
    exact (Nat.le_mul_of_pos_right _ yp).trans (Nat.le_add_right _ _)
  apply le_of_mul_le_mul_right _ (pow_pos h.mp (depth D))
  refine h.speed.trans ((Nat.pow_le_pow_left t _).trans_eq ?_)
  rw [mul_pow,mul_comm]

lemma greater {c : ℕ} (cl : 1<c) : c < σ 1 c := by
  rw [sigma_one_apply]
  have s : ({1,c} : Finset ℕ) ⊆ c.divisors := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    have cn : c≠0 := by omega
    rcases hk with rfl|rfl <;> simp [Nat.mem_divisors,cn]
  have t := sum_le_sum_of_subset_of_nonneg s
    (f:=fun a => a) (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair cl.ne] at t
  omega

def cap (B : ℕ) := B + ∑ c ∈ range (B+1), σ 1 c

lemma capped {c B : ℕ} (cb : c≤B) : σ 1 c ≤ cap B :=
  (single_le_sum (f:=fun a => σ 1 a) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le cb))).trans (Nat.le_add_left _ _)

#print axioms Linear.next
#print axioms Linear.estimate
#print axioms greater
#print axioms capped
end
end SigmaPulse

/-! An integral affine equation for any consecutive block of simple terms. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

def Step (c x y : ℕ) : Prop :=
  σ 1 c*x+c*(σ 1 c-1)=c*y

def Suit (B c : ℕ) := 1<c ∧ IsSquare c ∧ c≤B

lemma simple_step {c x y : ℕ} (sx : Simple x c) (st : y+1=σ 1 x) : Step c x y := by
  obtain ⟨_,sq,lt,p,pr,cp,rfl⟩ := sx
  have f : σ 1 p=p+1 := by
    simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) pr
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,f] at st
  have sn := Nat.sub_add_cancel (show 1 ≤ σ 1 c from le_trans lt.le (above (by omega)))
  unfold Step
  linear_combination c*sn - c*st

def Follows (c x : ℕ → ℕ) (L : ℕ) :=
  ∀ k, k<L → Step (c k) (x k) (x (k+1))

structure Form (B : ℕ) (c : ℕ → ℕ) (L M Q Z : ℕ) : Prop extends Linear (cap B) M Q Z where
  small : Q ≤ (cap B)^L
  offset : 0<L → 0<Z
  gap : 0<L → M<Q
  apply : ∀ x : ℕ → ℕ, Follows c x L → Q*x 0+Z=M*x L

lemma form {B : ℕ} {c : ℕ → ℕ} (L : ℕ) (ok : ∀ k, k<L → Suit B (c k)) :
    ∃ M Q Z : ℕ, Form B c L M Q Z := by
  induction L with
  | zero =>
    refine ⟨1,1,0,origin _,by simp,by simp,by simp,?_⟩
    intro x _
    simp
  | succ L ih =>
    obtain ⟨M,Q,Z,h⟩ := ih (fun k kl => ok k (by omega))
    obtain ⟨cg,sq,cb⟩ := ok L (by omega)
    have cp : 0<c L := by omega
    have cs := greater cg
    have sd := capped cb
    have so := sigma_odd cp sq
    refine ⟨_,_,_,h.toLinear.next cp cs sd so,?_,?_,?_,?_⟩
    · rw [pow_succ]
      exact Nat.mul_le_mul h.small sd
    · intro _
      have m := h.mp
      have a : 0<σ 1 (c L)-1 := by omega
      positivity
    · intro _
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left cs h.mp) (Nat.mul_le_mul_right _ h.mq)
    intro x st
    have v := h.apply x (fun k kl => st k (by omega))
    have sn := st L (by omega)
    unfold Step at sn
    linear_combination σ 1 (c L)*v+M*sn

#print axioms simple_step
#print axioms form
end
end SigmaPulse

/-! Only the fixed set of primes in a bounded alphabet is charged for the products of all multipliers. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

variable {D M Q Z y Y S T p e : ℕ}

def tax (D : ℕ) := (Nat.factorial D*Nat.factorial D)*(2*(D^2+1))

lemma slope_packet {v : ℕ} (h : Linear D M Q Z) (eq : Q*y+Z=M*Y)
    (sd : S≤D) (so : Odd S) (po : Odd p) (pl : 1<p) (yp : 0<Y)
    (st : y+1=S*T) (geom : T*(p-1)+1=p^(e+1))
    (vp : 0<v) (cv : Covers v Y) :
    Packet (Q*p*p^e) (Q*p*(tax D*p^2*v)) := by
  have mp := h.mp
  have qp := h.odd.pos
  have sp := so.pos
  have lp : 0<p-1 := by omega
  have fp := Nat.factorial_pos D
  have ne : (p-1)*(M*Y) ≠ Q*S*p^(e+1) := by
    intro heq
    have pd : 2 ∣ p-1 := by have := Nat.odd_iff.mp po; omega
    have k : 2 ∣ Q*S*p^(e+1) := heq ▸ dvd_mul_of_dvd_left pd _
    have o := Nat.odd_iff.mp ((h.odd.mul so).mul (po.pow (n:=e+1)))
    omega
  have cross : Q*S*p^(e+1)+Z*(p-1)=(p-1)*(M*Y)+Q*(S+(p-1)) := by
    rw [←geom]
    linear_combination (p-1)*eq-Q*(p-1)*st
  have err : Z≤Q*D^2 := by rw [mul_comm]; have := h.cost; omega
  obtain ⟨l,r⟩ := distance cross err (Nat.sub_le ..)
  have first : Covers (Nat.factorial D*p) (Q*S*p^(e+1)) := by
    intro a pr d
    rcases pr.dvd_mul.mp d with w|w
    · exact dvd_mul_of_dvd_left (times_cover h.cq sp sd _ pr w) _
    exact dvd_mul_of_dvd_right (pr.dvd_of_dvd_pow w) _
  have last : Covers ((p-1)*(Nat.factorial D*v)) ((p-1)*(M*Y)) := by
    intro a pr d
    exact pr.dvd_mul.mpr ((pr.dvd_mul.mp d).imp_right fun w =>
      pr.dvd_mul.mpr ((pr.dvd_mul.mp w).imp (h.cm a pr) (cv a pr)))
  have w := two_sided last first (by positivity) (by positivity)
    (by positivity) (by positivity) ne r l
  refine w.mono ?_ ?_
  · rw [pow_succ]
    exact (Nat.le_mul_of_pos_right (Q*p*p^e) sp).trans_eq (by ac_rfl)
  have small : S ≤ (D^2+1)*p :=
    le_trans (by nlinarith : S ≤ D^2+1) (Nat.le_mul_of_pos_right _ (by omega))
  rw [max_eq_right small]
  calc
    _ ≤ p*(Nat.factorial D*v)*(Nat.factorial D*p)*(2*Q*((D^2+1)*p)) := by
          gcongr; omega
    _ = _ := by unfold tax; ring

#print axioms slope_packet
end
end SigmaPulse

/-! A fixed prime support gives a power gap even across arbitrarily many intervening terms. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

set_option maxHeartbeats 1700000 in
theorem gap_algebra {d K B D x Y v p e Q a : ℕ}
    (deg : d = 216*depth D+72)
    (abc : PowerBound d K) (qp : 0<Q) (pp : 0<p) (px : p≤x) (p9 : p^9≤x)
    (ab : a≤B) (ve : x=a*p^e) (speed : Q≤Y^(depth D))
    (packet : Packet (Q*p*p^e) (Q*p*(tax D*p^2*v)))
    (ys : Y≤x^6) (vs : v^36≤B^36*x^27) :
    x ≤ ((B^d*K)^36*((tax D*B)^36)^(d+1)) := by
  have xp := pp.trans_le px
  have h := cancel abc (Nat.mul_pos qp pp) packet
  have top : Q*p ≤ x^(6*depth D+1) := by
    rw [pow_succ,pow_mul]
    exact Nat.mul_le_mul (speed.trans (Nat.pow_le_pow_left ys _)) px
  have tp : (tax D*p^2*v)^36 ≤ (tax D*B)^36*x^35 := by
    have a1 : (p^2)^36≤x^8 := by
      rw [← pow_mul,show 2*36=9*8 by decide,pow_mul]
      exact Nat.pow_le_pow_left p9 _
    rw [mul_pow,mul_pow,mul_pow (tax D) B]
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ a1) vs).trans_eq ?_
    rw [show (35:ℕ)=8+27 by decide,pow_add]
    ring
  have q : x^d ≤ (B^d*K)*(Q*p)*(tax D*p^2*v)^(d+1) := by
    calc
      x^d = a^d*(p^e)^d := by rw [ve,mul_pow]
      _ ≤ B^d*(K*(Q*p)*(tax D*p^2*v)^(d+1)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left ab _) h
      _ = _ := by ac_rfl
  have hh := Nat.pow_le_pow_left q 36
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul (tax D*p^2*v),mul_comm (d+1) 36,pow_mul (tax D*p^2*v)] at hh
  have final := hh.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left top 36)) (Nat.pow_le_pow_left tp (d+1)))
  let m := (6*depth D+1)*36+35*(d+1)
  have mul : d*36=m+1 := by unfold m; omega
  apply le_of_mul_le_mul_right _ (pow_pos xp m)
  refine le_trans (le_of_eq (show x*x^m=x^(d*36) by rw [mul,pow_succ']))
    (final.trans_eq ?_)
  unfold m
  rw [mul_pow ((tax D*B)^36),←pow_mul x (6*depth D+1),←pow_mul x 35,pow_add]
  ring

#print axioms gap_algebra
end
end SigmaPulse

/-! Every bounded simple word after a high prime power satisfies a uniform radical estimate. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

def Bound (B C : ℕ) : Prop :=
  ∀ x y Y a M Q Z v : ℕ, Linear (cap B) M Q Z → Q*y+Z=M*Y →
    0<y → 0<Y → a≤B → Strong x a → y+1=σ 1 x →
    0<v → Covers v Y → Y≤x^6 → v^36≤B^36*x^27 → x≤C

theorem bound (B : ℕ) : ∃ C : ℕ, Bound B C := by
  let D := cap B
  let d := 216*depth D+72
  obtain ⟨K,abc⟩ := power_bound (d:=d) (by unfold d; omega)
  refine ⟨(B^d*K)^36*((tax D*B)^36)^(d+1),?_⟩
  intro x y Y a M Q Z v h eq yp Yp ab sx step vp cv ys vs
  obtain ⟨ap,sq,p,e,pr,po,cp,high,xe⟩ := sx
  rw [xe,isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right _)] at step
  have geom : σ 1 (p^e)*(p-1)+1=p^(e+1) := by
    rw [sigma_one_apply_prime_pow pr,geom_sum_mul_of_one_le pr.pos,
      Nat.sub_add_cancel (show 1 ≤ p^(e+1) from pow_pos pr.pos _)]
  have p9 : p^9 ≤ x := by
    rw [xe]
    exact (Nat.pow_le_pow_right pr.pos high).trans (Nat.le_mul_of_pos_left _ ap)
  have px := (Nat.le_self_pow (by decide : 9≠0) p).trans p9
  have w := slope_packet h eq (capped ab) (sigma_odd ap sq) po pr.one_lt Yp step geom vp cv
  exact gap_algebra rfl abc h.odd.pos pr.pos px p9 ab xe (h.estimate yp eq) w ys vs

def Run (B : ℕ) (c x : ℕ → ℕ) (i j : ℕ) :=
  ∀ k, i≤k → k<j → Simple (x k) (c k) ∧ c k≤B ∧ x (k+1)+1=σ 1 (x k)

theorem Run.formula {B : ℕ} {c x : ℕ → ℕ} {i j : ℕ}
    (h : Run B c x i j) (ij : i≤j) :
    ∃ M Q Z, Linear (cap B) M Q Z ∧ Q*x i+Z=M*x j := by
  obtain ⟨M,Q,Z,t⟩ := form (B:=B) (c:=fun k => c (i+k)) (j-i) (by
    intro k hk
    obtain ⟨s,b,_⟩ := h (i+k) (by omega) (by omega)
    exact ⟨s.2.2.1,s.2.1,b⟩)
  refine ⟨M,Q,Z,t.toLinear,?_⟩
  have b := t.apply (fun k => x (i+k)) (by
    intro k hk
    obtain ⟨s,_,st⟩ := h (i+k) (by omega) (by omega)
    exact simple_step s st)
  simpa only [Nat.add_zero,Nat.add_sub_of_le ij] using b

#print axioms bound
#print axioms Run.formula
end
end SigmaPulse

/-! The next bounded high power is larger than the sixth power. A square endpoint requires a three-halves power gap. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

variable {x c : ℕ → ℕ} {i j B C : ℕ}

lemma ninth {Y b : ℕ} (h : Strong Y b) (bd : b≤B) :
    ∃ v : ℕ, 0<v ∧ Covers v Y ∧ v^9≤B^9*Y := by
  obtain ⟨bp,_,p,e,pr,_,_,g,rfl⟩ := h
  refine ⟨b*p,Nat.mul_pos bp pr.pos,?_,?_⟩
  · intro r rp dr
    exact rp.dvd_mul.mpr ((rp.dvd_mul.mp dr).imp_right rp.dvd_of_dvd_pow)
  rw [mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left bd _)
    ((Nat.pow_le_pow_right pr.pos g).trans (Nat.le_mul_of_pos_left _ bp))

theorem Bound.next_high (b : Bound B C) (ij : i<j)
    (r : Run B c x (i+1) j) (h : C<x i) (xp : 0<x (i+1)) (yp : 0<x j)
    (s : Strong (x i) (c i)) (t : Strong (x j) (c j)) (st : x (i+1)+1=σ 1 (x i))
    (ic : c i≤B) (jc : c j≤B) : (x i)^6<x j := by
  obtain ⟨M,Q,Z,u,eq⟩ := r.formula ij
  obtain ⟨v,vp,cv,v9⟩ := ninth t jc
  by_contra! ys
  apply h.not_ge (b _ _ _ _ _ _ _ _ u eq xp yp ic s st vp cv ys ?_)
  have v4 := Nat.pow_le_pow_left v9 4
  rw [←pow_mul,mul_pow,←pow_mul] at v4
  exact v4.trans (Nat.mul_le_mul_left (B^36)
    ((Nat.pow_le_pow_left ys 4).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (show 0<x i by omega) (by decide))))

theorem Bound.next_square (b : Bound B C) (ij : i<j)
    (r : Run B c x (i+1) j) (h : C<x i) (xp : 0<x (i+1)) (yp : 0<x j)
    (s : Strong (x i) (c i)) (t : IsSquare (x j)) (st : x (i+1)+1=σ 1 (x i))
    (ic : c i≤B) : (x i)^3<(x j)^2 := by
  obtain ⟨M,Q,Z,u,eq⟩ := r.formula ij
  obtain ⟨v,ve⟩ := t
  rw [←pow_two] at ve
  have vp : 0<v := Nat.pos_of_ne_zero fun e => by rw [e] at ve; simp [ve] at yp
  have cv : Covers v (x j) := by
    intro a pr d
    rw [ve] at d
    exact pr.dvd_of_dvd_pow d
  by_contra! ys
  have xi : 0<x i := by omega
  have bp := s.1.trans_le ic
  have y6 := (Nat.le_self_pow (by decide : 2≠0) (x j)).trans
    (ys.trans (Nat.pow_le_pow_right xi (by decide : 3≤6)))
  apply h.not_ge (b _ _ _ _ _ _ _ _ u eq xp yp ic s st vp cv y6 ?_)
  apply le_trans _ (Nat.le_mul_of_pos_left _ (pow_pos bp 36))
  rw [ve,←pow_mul] at ys
  have a := Nat.pow_le_pow_left ys 9
  rw [←pow_mul,←pow_mul] at a
  exact a

#print axioms Bound.next_high
#print axioms Bound.next_square
end
end SigmaPulse

/-! A repeated affine word carries a fixed positive shift through any number of copies. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

variable {B L M Q Z : ℕ} {c : ℕ → ℕ}

def Tile (c x : ℕ → ℕ) (a L n : ℕ) :=
  ∀ i, i<n → Follows c (fun k => x (a+L*i+k)) L

lemma shift_identity {x y : ℕ} (mq : M≤Q) (eq : Q*x+Z=M*y) :
    M*((Q-M)*y+Z)=Q*((Q-M)*x+Z) := by
  have s := Nat.sub_add_cancel mq
  linear_combination Z*s - (Q-M)*eq

theorem Form.shift (w : Form B c L M Q Z) {x : ℕ → ℕ} {a n : ℕ}
    (h : Tile c x a L n) :
    M^n*((Q-M)*x (a+L*n)+Z)=Q^n*((Q-M)*x a+Z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have v := w.apply _ (h n (by omega))
    simp only [Nat.add_zero] at v
    have u := shift_identity w.mq v
    have t := ih (fun i il => h i (by omega))
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ,pow_succ Q]
    calc
      _ = M^n*(M*((Q-M)*x (a+L*n+L)+Z)) := by ac_rfl
      _ = _ := by
        rw [u, mul_left_comm, t]
        ac_rfl

lemma Form.shift_cover (w : Form B c L M Q Z) {x : ℕ → ℕ} {a n : ℕ}
    (h : Tile c x a L n) :
    Covers ((Nat.factorial (cap B))*((Q-M)*x a+Z)) ((Q-M)*x (a+L*n)+Z) := by
  intro p pr d
  have u : p ∣ Q^n*((Q-M)*x a+Z) := by
    rw [← w.shift h]
    exact dvd_mul_of_dvd_right d _
  exact pr.dvd_mul.mpr ((pr.dvd_mul.mp u).imp_left fun pd => w.cq p pr (pr.dvd_of_dvd_pow pd))

def Period (c : ℕ → ℕ) (a L n : ℕ) : Prop :=
  ∀ j, a≤j → j+L<n → c (j+L)=c j

lemma Period.spread {a n : ℕ} (h : Period c a L n) (i k : ℕ)
    (p : a+L*i+k<n) : c (a+L*i+k)=c (a+k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ] at p ⊢
    rw [show a+(L*i+L)+k=a+L*i+k+L by omega,h _ (by omega) (by omega)]
    exact ih (by omega)

#print axioms Form.shift
#print axioms Form.shift_cover
#print axioms Period.spread
end
end SigmaPulse

/-! An upper bound at the end of an arbitrary number of copies of one simple word. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

def fee (B L : ℕ) := (cap B)^L*(1+(cap B)^2)
def price (B L : ℕ) := fee B L*Nat.factorial (cap B)*fee B L*fee B L

variable {B L M Q Z : ℕ} {c : ℕ → ℕ}

lemma Form.fee_bound (w : Form B c L M Q Z) :
    Q-M+Z≤fee B L := by
  have z : Z≤(cap B)^2*Q := (Nat.le_add_right _ _).trans w.cost
  calc
    _ ≤ Q+(cap B)^2*Q := Nat.add_le_add (Nat.sub_le ..) z
    _ = Q*(1+(cap B)^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ w.small

lemma Form.paid {y Y v : ℕ} (w : Form B c L M Q Z) (lp : 0<L) (yp : 0<y)
    (Yp : 0<Y) (vp : 0<v) (cv : Covers v Y)
    (cv' : Covers (Nat.factorial (cap B)*((Q-M)*y+Z)) ((Q-M)*Y+Z)) :
    Packet Y (price B L*y*v) := by
  have bp := Nat.sub_pos_of_lt (w.gap lp)
  have zp := w.offset lp
  have cp : Covers ((Q-M)*v) ((Q-M)*Y) := by
    intro a pr d
    exact pr.dvd_mul.mpr ((pr.dvd_mul.mp d).imp_right (cv a pr))
  have r := any_packet cv' cp (by positivity) (by positivity) (by positivity)
    (Nat.lt_add_of_pos_right zp)
  refine r.mono ((Nat.le_mul_of_pos_left _ bp).trans (Nat.le_add_right _ _)) ?_
  rw [Nat.add_sub_cancel_left]
  have t := w.fee_bound
  have b : Q-M≤fee B L := by omega
  have z : Z≤fee B L := by omega
  have p : (Q-M)*y+Z ≤ fee B L*y := by
    refine le_trans ?_ (Nat.mul_le_mul_right y t)
    rw [add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right Z yp) _
  calc
    _ ≤ Nat.factorial (cap B)*(fee B L*y)*(fee B L*v)*fee B L := by gcongr
    _ = _ := by unfold price; ac_rfl

theorem Form.end_high {x : ℕ → ℕ} {a n b K : ℕ}
    (w : Form B c L M Q Z) (lp : 0<L) (h : Tile c x a L n)
    (yp : 0<x a) (Yp : 0<x (a+L*n))
    (s : Strong (x (a+L*n)) b) (bd : b≤B) (abc : PowerBound 8 K) :
    x (a+L*n)^7 ≤ K*(price B L*B)^9*x a^9 := by
  obtain ⟨v,vp,cv,vg⟩ := ninth s bd
  have r := packet_power abc (w.paid lp yp Yp vp cv (w.shift_cover h))
  rw [mul_pow,←mul_assoc] at r
  apply le_of_mul_le_mul_right _ Yp
  rw [← pow_succ]
  exact (r.trans (Nat.mul_le_mul_left _ vg)).trans_eq (by simp only [mul_pow]; ring)

#print axioms Form.paid
#print axioms Form.end_high
end
end SigmaPulse

/-! Control the last full periods and the remaining prefix separately. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

variable {x c : ℕ → ℕ} {B L i j n K : ℕ}

def unit (B : ℕ) := 2*cap B+1

lemma walk_step {y Y f : ℕ} (s : Simple y f) (fb : f≤B) (st : Y+1=σ 1 y) :
    Y ≤ unit B*y := by
  obtain ⟨_,_,g,p,pr,cp,rfl⟩ := s
  have f1 : σ 1 p=p+1 := by
    simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) pr
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,f1] at st
  have pp := pr.pos
  have u : p+1≤2*(f*p) := by
    have := Nat.le_mul_of_pos_left p (show 0<f by omega)
    omega
  calc
    _ ≤ σ 1 f*(p+1) := by omega
    _ ≤ cap B*(2*(f*p)) := Nat.mul_le_mul (capped fb) u
    _ = (2*cap B)*(f*p) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

lemma Run.cost (r : Run B c x i j) (ij : i≤j) :
    x j≤unit B^(j-i)*x i := by
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j ij ih =>
    obtain ⟨s,fb,st⟩ := r j ij (by omega)
    have h := ih (fun k kl ku => r k kl (by omega))
    rw [Nat.succ_sub ij,pow_succ',mul_assoc]
    exact (walk_step s fb st).trans (Nat.mul_le_mul_left _ h)

def mark (B L K : ℕ) := K*(price B L*B)^9+1

theorem tiled {b : ℕ} (r : Run B c x i (i+L*n))
    (per : Period c i L (i+L*n)) (lp : 0<L)
    (yp : 0<x i) (Yp : 0<x (i+L*n))
    (s : Strong (x (i+L*n)) b) (bd : b≤B) (abc : PowerBound 8 K) :
    x (i+L*n)^7 ≤ mark B L K*x i^9 := by
  by_cases z : n=0
  · rw [z,mul_zero,add_zero]
    exact (Nat.pow_le_pow_right yp (by decide : 7≤9)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have ln : L≤L*n := Nat.le_mul_of_pos_right L (by omega)
  obtain ⟨M,Q,Z,w⟩ := form (c:=fun k => c (i+k)) (B:=B) L (by
    intro k kl
    obtain ⟨t,cb,_⟩ := r (i+k) (by omega) (by omega)
    exact ⟨t.2.2.1,t.2.1,cb⟩)
  have tile : Tile (fun k => c (i+k)) x i L n := by
    intro m ml k kl
    have a := Nat.mul_le_mul_left L ml
    rw [Nat.mul_succ] at a
    have v : i+L*m+k < i+L*n := by omega
    obtain ⟨t,_,st⟩ := r (i+L*m+k) (by omega) v
    have e := simple_step t st
    rw [per.spread m k v] at e
    exact e
  exact (w.end_high lp tile yp Yp s bd abc).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

#print axioms Run.cost
#print axioms tiled
end
end SigmaPulse

/-! A period of arbitrary length at the end of a simple interval forces a lower bound on its starting height. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

variable {B L K i j b : ℕ} {c x : ℕ → ℕ}

def overhead (B L K : ℕ) := mark B L K*(unit B^L)^9

theorem suffix (r : Run B c x i j) (ij : i≤j) (xp : ∀ a, 0<x a)
    (per : Period c i L j) (lp : 0<L) (s : Strong (x j) b) (bd : b≤B)
    (abc : PowerBound 8 K) :
    x j^7 ≤ overhead B L K*x i^9 := by
  let a := i+(j-i)%L
  let n := (j-i)/L
  have k := Nat.mod_add_div (j-i) L
  have sm := Nat.mod_lt (j-i) lp
  have eq : a+L*n=j := by unfold a n; omega
  have ia : i≤a := Nat.le_add_right ..
  have aj : a≤j := by omega
  have low : a-i≤L := by unfold a; omega
  have p : Period c a L (a+L*n) := fun l la lt => per l (by omega) (by omega)
  have t : Run B c x a (a+L*n) := fun l la lt => r l (by omega) (by omega)
  have sr : Strong (x (a+L*n)) b := by rw [eq]; exact s
  have h := tiled t p lp (xp a) (xp _) sr bd abc
  rw [eq] at h
  have m : Run B c x i a := fun l il la => r l il (by omega)
  have u := (m.cost ia).trans
    (Nat.mul_le_mul_right (x i) (Nat.pow_le_pow_right (show 0<unit B from Nat.succ_pos _) low))
  refine (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u 9))).trans_eq ?_
  rw [mul_pow]
  unfold overhead
  ac_rfl

theorem suffix_growth (r : Run B c x (i+1) j) (ij : i<j) (xp : ∀ a, 0<x a)
    (per : Period c (i+1) L j) (lp : 0<L) (s : Strong (x j) b) (bd : b≤B)
    (abc : PowerBound 8 K) (st : x (i+1)+1=σ 1 (x i)) (jump : x i^6<x j) :
    x j^4 ≤ overhead B L K*2^9 := by
  have h := suffix r ij xp per lp s bd abc
  have a : x (i+1)≤2*x i^2 := calc
    _ ≤ σ 1 (x i) := by omega
    _ ≤ _ := by simpa using sigma_power (x i) 1 (xp i) (by decide)
  have b1 : (x i^2)^9 ≤ x j^3 := by
    rw [←pow_mul,show (2:ℕ)*9=6*3 by decide,pow_mul]
    exact Nat.pow_le_pow_left jump.le _
  have u : x (i+1)^9≤2^9*x j^3 := by
    refine (Nat.pow_le_pow_left a 9).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ b1
  apply le_of_mul_le_mul_right _ (pow_pos (xp j) 3)
  rw [←pow_add,mul_assoc]
  exact h.trans (Nat.mul_le_mul_left _ u)

#print axioms suffix
#print axioms suffix_growth
end
end SigmaPulse

/-! Repeated affine maps on residues force a return even if their denominators are not invertible. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

variable {x : ℕ → ℕ} {p M Q Z i j : ℕ}

lemma rewind (cop : p.Coprime Q)
    (st : ∀ k, k<p → Q*x k+Z=M*x (k+1)) (ij : i<j) (jp : j≤p)
    (h : x i ≡ x j [MOD p]) :
    ∃ k, 0<k ∧ k≤p ∧ x 0 ≡ x k [MOD p] := by
  induction i generalizing j with
  | zero => exact ⟨j,ij,jp,h⟩
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      apply ih (j:=j) (by omega) (by omega)
      apply Nat.ModEq.cancel_left_of_coprime cop
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n:=p) Z)
      rw [st i (by omega),st j (by omega)]
      exact h.mul_left M

theorem loop (pp : 0<p) (cop : p.Coprime Q)
    (st : ∀ k, k<p → Q*x k+Z=M*x (k+1)) (zero : p ∣ x 0) :
    ∃ k, 0<k ∧ k≤p ∧ p ∣ x k := by
  have lt : #(range p)< #(range (p+1)) := by simp
  obtain ⟨a,ha,b,hb,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to lt
    (f:=fun k => x k%p) (fun k _ => mem_range.mpr (Nat.mod_lt _ pp))
  replace ha := mem_range.mp ha
  replace hb := mem_range.mp hb
  have v : x a ≡ x b [MOD p] := eq
  obtain ⟨k,kp,ku,ke⟩ : ∃ k, 0<k ∧ k≤p ∧ x 0 ≡ x k [MOD p] := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact rewind cop st h (by omega) v
    exact rewind cop st h (by omega) v.symm
  exact ⟨k,kp,ku,Nat.modEq_zero_iff_dvd.mp (ke.symm.trans (Nat.modEq_zero_iff_dvd.mpr zero))⟩

#print axioms rewind
#print axioms loop
end
end SigmaPulse

/-! A finite bound for the repetition of a simple word, using the prime at the first position. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

variable {x c : ℕ → ℕ} {L B i p : ℕ}

theorem no_loop (inc : StrictMono x) (lp : 0<L)
    (pr : p.Prime) (big : cap B<p) (val : x i=c i*p)
    (per : Period c i L (i+L*p+1)) (r : Run B c x i (i+L*p+1)) : False := by
  have lp' := Nat.le_mul_of_pos_right L pr.pos
  obtain ⟨M,Q,Z,w⟩ := form (c:=fun k => c (i+k)) (B:=B) L (by
    intro k kl
    obtain ⟨s,b,_⟩ := r (i+k) (by omega) (by omega)
    exact ⟨s.2.2.1,s.2.1,b⟩)
  have cop := pr.coprime_iff_not_dvd.mpr
    (show ¬p ∣ Q from fun v => big.not_ge ((pr.dvd_factorial).mp (w.cq p pr v)))
  have st (k : ℕ) (ku : k<p) :
      Q*x (i+L*k)+Z=M*x (i+L*(k+1)) := by
    have a := Nat.mul_le_mul_left L ku
    rw [Nat.mul_succ] at a
    have v := w.apply (fun j => x (i+L*k+j)) (by
      intro j jl
      have jj : i+L*k+j < i+L*p+1 := by omega
      obtain ⟨s,_,z⟩ := r (i+L*k+j) (by omega) jj
      have e := simple_step s z
      rw [per.spread k j jj] at e
      exact e)
    rw [Nat.mul_succ,← add_assoc]
    exact v
  obtain ⟨m,mp,mu,d⟩ := loop (x:=fun k => x (i+L*k)) pr.pos cop st (by simp [val])
  have a := Nat.mul_le_mul_left L mu
  have pp := Nat.mul_pos lp mp
  obtain ⟨⟨_,_,cl,q,qr,_,e⟩,b,_⟩ := r (i+L*m) (by omega) (by omega)
  have ci : c (i+L*m)=c i := by simpa using per.spread m 0 (by omega)
  have d' : p ∣ c (i+L*m)*q := e ▸ d
  have pq : p=q := by
    rcases pr.dvd_mul.mp d' with t|t
    · have bcm : B≤cap B := Nat.le_add_right ..
      have := Nat.le_of_dvd (show 0<c (i+L*m) by omega) t
      omega
    exact (Nat.prime_dvd_prime_iff_eq pr qr).mp t
  have t := inc (show i < i+L*m by omega)
  rw [val,e,ci,pq] at t
  exact t.false

#print axioms no_loop
end
end SigmaPulse

/-! An eventually periodic cofactor sequence cannot support an infinite simple or high-power orbit. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

variable {x c : ℕ → ℕ} {N L B : ℕ}

structure Tail (x c : ℕ → ℕ) (N L B : ℕ) : Prop where
  inc : StrictMono x
  pos : ∀ i, 0< x i
  step : ∀ i, x (i+1)+1=σ 1 (x i)
  per : ∀ i, N≤ i → c (i+L)=c i
  small : ∀ i, N≤ i → c i≤ B
  length : 0< L
  split : ∀ i, N≤ i → Simple (x i) (c i) ∨ Strong (x i) (c i)

lemma Tail.frequently (h : Tail x c N L B) (a : ℕ) : ∃ i, a< i ∧ Strong (x i) (c i) := by
  by_contra! no
  let i := N+a+B*cap B+1
  have ni : N≤ i := by unfold i; omega
  have ai : a< i := by unfold i; omega
  have simple (k : ℕ) (ik : i≤ k) : Simple (x k) (c k) :=
    (h.split k (by omega)).resolve_right (no k (by omega))
  obtain ⟨_,_,_,p,pr,_,val⟩ := simple i le_rfl
  have big : cap B< p := by
    by_contra! le
    have t : i≤ x i := h.inc.id_le _
    have u := Nat.mul_le_mul (h.small i ni) le
    rw [val] at t
    have z : i≤B*cap B := t.trans u
    unfold i at z
    omega
  exact no_loop h.inc h.length pr big val
    (fun k l _ => h.per k (by omega))
    (fun k l _ => ⟨simple k l,h.small k (by omega),h.step k⟩)

theorem impossible (h : Tail x c N L B) : False := by
  classical
  obtain ⟨C,bd⟩ := bound B
  obtain ⟨K,abc⟩ := power_bound (d:=8) (by decide)
  obtain ⟨i,large,s⟩ := h.frequently (N+C+overhead B L K*2^9)
  have ni : N≤ i := by omega
  have xi : i≤ x i := h.inc.id_le _
  have ex := h.frequently i
  let j := Nat.find ex
  obtain ⟨ij,t⟩ : i< j ∧ Strong (x j) (c j) := Nat.find_spec ex
  have r : Run B c x (i+1) j := by
    intro k lk kj
    exact ⟨(h.split k (by omega)).resolve_right
      (fun v => Nat.find_min ex kj ⟨lk,v⟩),h.small k (by omega),h.step k⟩
  have jump := bd.next_high ij r (by omega) (h.pos _) (h.pos _) s t (h.step i)
    (h.small i ni) (h.small j (by omega))
  have per : Period c (i+1) L j := fun k ik _ => h.per k (by omega)
  have u := suffix_growth r ij h.pos per h.length t (h.small j (by omega)) abc (h.step i) jump
  have high := (show j≤ x j from h.inc.id_le _).trans
    ((Nat.le_self_pow (by decide : 4≠0) (x j)).trans u)
  omega

#print axioms Tail.frequently
#print axioms impossible
end
end SigmaPulse

/-! Aperiodicity of every counterexample to the odd nonsquare branch. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

lemma period_bound {c : ℕ → ℕ} {N L : ℕ} (lp : 0< L)
    (per : ∀ i, N≤ i → c (i+L)=c i) :
    ∃ B, ∀ i, N≤ i → c i≤ B := by
  let B := ∑ k ∈ range (N+L), c k
  refine ⟨B,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro ni
    by_cases il : i< N+L
    · exact single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_range.mpr il)
    have s := per (i-L) (by omega)
    rw [Nat.sub_add_cancel (by omega : L≤ i)] at s
    rw [s]
    exact ih (i-L) (by omega) (by omega)

theorem aperiodic {x c : ℕ → ℕ} (z : Pattern x c) (N L : ℕ) (lp : 0< L) :
    ∃ i, N≤ i ∧ c (i+L)≠c i := by
  by_contra! h
  obtain ⟨B,b⟩ := period_bound lp h
  exact impossible (x:=x) (c:=c) (N:=N) (L:=L) (B:=B)
    ⟨z.inc,z.xp,z.step,h,b,lp,fun i _ => z.split i⟩

theorem odd_equations {p e u : ℕ → ℕ} (z : Equations p e u) (N L : ℕ) (lp : 0< L) :
    ∃ i, N≤ i ∧ u (i+L)≠u i := by
  obtain ⟨i,ni,ne⟩ := aperiodic z.pattern N L lp
  exact ⟨i,ni,fun eq => ne (congrArg (·^2) eq)⟩

#print axioms aperiodic
#print axioms odd_equations
end
end SigmaPulse
