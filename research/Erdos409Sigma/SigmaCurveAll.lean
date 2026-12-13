import Mathlib

/-! A rational polynomial carrying an unbounded positive parameter to values tending to infinity has positive degree and positive leading coefficient. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {u : Ultrafilter ℕ} {x y : ℕ → ℕ} {f g : ℚ[X]}

def Rises (f : ℚ[X]) : Prop := 0 < f.natDegree ∧ 0 < f.leadingCoeff

lemma Rises.limit (h : Rises f) :
    Tendsto (fun t : ℚ => f.eval t) atTop atTop :=
  tendsto_atTop_of_leadingCoeff_nonneg f (natDegree_pos_iff_degree_pos.mp h.1) h.2.le

lemma Rises.ne (h : Rises f) : f ≠ 0 := by
  intro e
  exact (ne_of_gt h.1) (by simp [e])

lemma rises_of_limit {z : ℕ → ℚ} (v : Tendsto z (u : Filter ℕ) atTop)
    (w : Tendsto (fun n => f.eval (z n)) (u : Filter ℕ) atTop) : Rises f := by
  have d : 0 < f.natDegree := by
    by_contra! b
    obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp (by omega : f.natDegree=0)
    obtain ⟨i,h⟩ := (w.eventually (eventually_gt_atTop c)).exists
    simp at h
  refine ⟨d,?_⟩
  by_contra! b
  have r := (tendsto_atBot_of_leadingCoeff_nonpos f
    (natDegree_pos_iff_degree_pos.mp d) b).comp v
  obtain ⟨i,s,t⟩ := ((w.eventually (eventually_gt_atTop 0)).and
    (r.eventually (eventually_lt_atBot 0))).exists
  exact lt_asymm s t

lemma identity {z : ℕ → ℚ} (v : Tendsto z (u : Filter ℕ) atTop)
    (h : ∀ᶠ n in (u : Filter ℕ), f.eval (z n)=g.eval (z n)) : f = g := by
  apply eq_of_infinite_eval_eq
  intro b
  obtain ⟨x,w⟩ := b.bddAbove
  obtain ⟨n,p,q⟩ := (h.and (v.eventually (eventually_gt_atTop x))).exists
  exact q.not_ge (w (show z n ∈ {t | f.eval t = g.eval t} from p))

#print axioms Rises.limit
#print axioms Rises.ne
#print axioms rises_of_limit
#print axioms identity
end
end SigmaCurve

/-! Both sides of a transition have the same leading data at the input. The two coordinates may have different degrees. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {u : Ultrafilter ℕ} {x y : ℕ → ℕ} {f g : ℚ[X]}

lemma Rises.add_low (h : Rises f) (w : g.natDegree < f.natDegree) :
    Rises (f+g) ∧ (f+g).natDegree=f.natDegree ∧ (f+g).leadingCoeff=f.leadingCoeff := by
  have d := natDegree_add_eq_left_of_natDegree_lt w
  have l := leadingCoeff_add_of_degree_lt' (degree_lt_degree w)
  exact ⟨⟨d.symm ▸ h.1,l.symm ▸ h.2⟩,d,l⟩

lemma Rises.prod (h : Rises f) (w : Rises g) : Rises (f*g) := by
  unfold Rises
  rw [natDegree_mul h.ne w.ne,leadingCoeff_mul]
  exact ⟨Nat.add_pos_left h.1 _,mul_pos h.2 w.2⟩

lemma Rises.sq (h : Rises f) : Rises (f^2) := by
  simpa only [pow_two] using h.prod h

abbrev Frame := ℚ[X] × ℚ[X]

namespace Frame

variable {c : Frame}
def live (c : Frame) : Prop := Rises c.1 ∧ Rises c.2
def head (c : Frame) : ℚ[X] := c.2*c.1^2
def next (c : Frame) : ℚ[X] := (c.2+1)*(c.1^2+c.1+1)-1

lemma live.head_rises (h : live c) : Rises (head c) := h.2.prod h.1.sq

lemma live.principal (h : live c) :
    Rises (next c) ∧ (next c).natDegree=(head c).natDegree ∧
    (next c).leadingCoeff=(head c).leadingCoeff := by
  obtain ⟨v,a,b⟩ := h.2.add_low (g:=1) (by simpa using h.2.1)
  obtain ⟨w,e,f⟩ := h.1.sq.add_low (g:=c.1) (by rw [natDegree_pow];have := h.1.1;omega)
  obtain ⟨r,g,j⟩ := w.add_low (g:=1) (by simpa using w.1)
  have u := v.prod r
  obtain ⟨s,k,l⟩ := u.add_low (g:=-1) (by simpa using u.1)
  rw [next,sub_eq_add_neg,head]
  refine ⟨s,?_,?_⟩
  · rw [k,natDegree_mul v.ne r.ne,natDegree_mul h.2.ne h.1.sq.ne,a,g,e]
  · rw [l,leadingCoeff_mul,leadingCoeff_mul,b,j,f]

end Frame

#print axioms Rises.add_low
#print axioms Rises.prod
#print axioms Rises.sq
#print axioms Frame.live.head_rises
#print axioms Frame.live.principal
end
end SigmaCurve

/-! In a sequence of exact polynomial transitions the degree of the state never increases. Past a minimum every change of parameter is affine. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {c : ℕ → Frame} {s : ℕ → ℚ[X]} {i j : ℕ}

structure Route (c : ℕ → Frame) (s : ℕ → ℚ[X]) : Prop where
  good : ∀ i, Frame.live (c i)
  up : ∀ i, Rises (s i)
  step : ∀ i, (Frame.head (c (i+1))).comp (s i) = Frame.next (c i)

def rank (c : ℕ → Frame) (i : ℕ) := (Frame.head (c i)).natDegree

namespace Route
variable (r : Route c s)
include r

lemma positive (i : ℕ) : 0 < rank c i := (r.good i).head_rises.1

lemma degree (i : ℕ) : rank c (i+1) * (s i).natDegree = rank c i := by
  have v := congrArg natDegree (r.step i)
  rw [natDegree_comp,(r.good i).principal.2.1] at v
  exact v

lemma decline : Antitone (rank c) := by
  apply antitone_nat_of_succ_le
  intro i
  exact (Nat.le_mul_of_pos_right _ (r.up i).1).trans (r.degree i).le

lemma tail : ∃ m : ℕ, ∀ i : ℕ, rank c (m+i)=rank c m ∧ (s (m+i)).natDegree=1 := by
  have h : ∃ d : ℕ, ∃ n : ℕ, rank c n=d := ⟨_,0,rfl⟩
  obtain ⟨m,a⟩ := Nat.find_spec h
  have e (j : ℕ) (u : m ≤ j) : rank c j=rank c m :=
    le_antisymm (r.decline u) (a.le.trans (Nat.find_min' h ⟨j,rfl⟩))
  refine ⟨m,fun i => ⟨e _ (by omega),?_⟩⟩
  have p := r.degree (m+i)
  rw [e (m+i+1) (by omega),e (m+i) (by omega)] at p
  exact (Nat.mul_eq_left (r.positive m).ne').mp p

lemma major (i : ℕ) :
    (Frame.head (c (i+1))).leadingCoeff * (s i).leadingCoeff^(rank c (i+1)) =
    (Frame.head (c i)).leadingCoeff := by
  have v := congrArg leadingCoeff (r.step i)
  rw [leadingCoeff_comp (r.up i).1.ne',(r.good i).principal.2.2] at v
  exact v

end Route

#print axioms Route.positive
#print axioms Route.degree
#print axioms Route.decline
#print axioms Route.tail
#print axioms Route.major
end
end SigmaCurve

/-! The accumulated slope along an affine portion is determined by its endpoint frames. In particular the slope around any return is one. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {c : ℕ → Frame} {s : ℕ → ℚ[X]} {i j : ℕ}

def scale (s : ℕ → ℚ[X]) (i : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => (s (i+k)).leadingCoeff*scale s i k

def Principal (x y : Frame) (a : ℚ) : Prop :=
  0 < a ∧ (Frame.head y).leadingCoeff * a^(Frame.head y).natDegree =
    (Frame.head x).leadingCoeff

def factor (x y : Frame) : ℚ :=
  if h : ∃ a, Principal x y a then h.choose else 1

lemma Principal.unique {x y : Frame} (g : Frame.live y) {a b : ℚ}
    (p : Principal x y a) (q : Principal x y b) : a=b :=
  (pow_left_inj₀ p.1.le q.1.le g.head_rises.1.ne').mp
    (mul_left_cancel₀ g.head_rises.2.ne' (p.2.trans q.2.symm))

lemma Principal.eq {x y : Frame} (g : Frame.live y) {a : ℚ}
    (p : Principal x y a) : a = factor x y := by
  have e : ∃ a, Principal x y a := ⟨a,p⟩
  unfold factor
  split
  · rename_i v
    exact p.unique g v.choose_spec
  · contradiction

structure Stable (c : ℕ → Frame) (s : ℕ → ℚ[X]) : Prop extends Route c s where
  same : ∀ i, rank c i=rank c 0
  linear : ∀ i, (s i).natDegree=1

namespace Stable
variable (r : Stable c s)
include r

lemma principal (i k : ℕ) : Principal (c i) (c (i+k)) (scale s i k) := by
  induction k with
  | zero => exact ⟨one_pos,by simp [scale]⟩
  | succ k ih =>
    rw [scale,←Nat.add_assoc]
    refine ⟨mul_pos (r.up _).2 ih.1,?_⟩
    change _ * _ ^ rank c (i+k+1) = _
    rw [mul_pow,←mul_assoc,r.toRoute.major (i+k),
      (r.same (i+k+1)).trans (r.same (i+k)).symm]
    exact ih.2

lemma determined (i k : ℕ) : scale s i k = factor (c i) (c (i+k)) :=
  (r.principal i k).eq (r.good _)

lemma loop (h : c (i+j)=c i) : scale s i j=1 := by
  exact (r.principal i j).unique (r.good _) ⟨one_pos,by simp [h]⟩

end Stable

#print axioms Principal.unique
#print axioms Principal.eq
#print axioms Stable.principal
#print axioms Stable.determined
#print axioms Stable.loop
end
end SigmaCurve

/-! Integer shifts by a sufficiently divisible step preserve integrality of a rational polynomial at any integral anchor. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {c : ℕ → Frame} {s : ℕ → ℚ[X]} {i j : ℕ}

def Respects (f : ℚ[X]) (d : ℕ) : Prop := ∀ a b : ℤ, a ≡ b [ZMOD (d:ℤ)] →
    ∃ k : ℤ, f.eval (b:ℚ) = f.eval (a:ℚ) + k

lemma respects (f : ℚ[X]) : ∃ d : ℕ, 0 < d ∧ Respects f d := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨d,u,v⟩ := hf
    obtain ⟨e,w,z⟩ := hg
    refine ⟨d*e,Nat.mul_pos u w,fun a b l => ?_⟩
    rw [Nat.cast_mul] at l
    obtain ⟨k,h⟩ := v a b (l.of_dvd (dvd_mul_right _ _))
    obtain ⟨j,t⟩ := z a b (l.of_dvd (dvd_mul_left _ _))
    refine ⟨k+j,?_⟩
    rw [eval_add,eval_add,h,t,Int.cast_add]
    ring
  | monomial n c =>
    refine ⟨c.den,c.den_pos,fun a b h => ?_⟩
    obtain ⟨k,e⟩ := Int.modEq_iff_dvd.mp (h.pow n)
    have l : (b:ℚ)^n-(a:ℚ)^n=c.den*(k:ℚ) := by exact_mod_cast e
    refine ⟨c.num*k,?_⟩
    rw [eval_monomial,eval_monomial,Int.cast_mul,←c.den_mul_eq_num]
    linear_combination c*l

def Allows (f : ℚ[X]) (w : ℚ) (d : ℕ) : Prop := ∀ (x : ℕ) (h : ℤ), (d:ℤ) ∣ h →
    ∃ k : ℤ, f.eval ((x:ℚ)+w*h) = f.eval (x:ℚ)+k

lemma allows (f : ℚ[X]) (w : ℚ) : ∃ d : ℕ, 0 < d ∧ Allows f w d := by
  obtain ⟨d,u,v⟩ := respects f
  refine ⟨w.den*d,Nat.mul_pos w.den_pos u,?_⟩
  rintro x _ ⟨a,rfl⟩
  obtain ⟨k,h⟩ := v x ((x:ℤ)+d*(w.num*a)) (Int.modEq_iff_dvd.mpr ⟨w.num*a,by ring⟩)
  refine ⟨k,?_⟩
  push_cast at h ⊢
  rw [←h]
  congr 1
  rw [←w.den_mul_eq_num]
  ring

#print axioms respects
#print axioms allows
end
end SigmaCurve

/-! One modulus works for all pairs of frames, even when the distance traversed between them is arbitrary. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {c : ℕ → Frame} {s : ℕ → ℚ[X]} {i j : ℕ}

lemma Allows.enlarge {f : ℚ[X]} {w : ℚ} {d e : ℕ}
    (a : Allows f w d) (m : d ∣ e) : Allows f w e :=
  fun x h b => a x h (dvd_trans (Int.ofNat_dvd.mpr m) b)

def Compatible (V : Finset Frame) (d : ℕ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, Allows y.1 (factor x y) d ∧ Allows y.2 (factor x y) d

lemma common (V : Finset Frame) : ∃ d : ℕ, 0 < d ∧ Compatible V d := by
  choose a p r using fun e : Frame × Frame => allows e.2.1 (factor e.1 e.2)
  choose b q s using fun e : Frame × Frame => allows e.2.2 (factor e.1 e.2)
  let D (e : Frame × Frame) := a e * b e
  refine ⟨∏ e ∈ V ×ˢ V, D e, prod_pos (fun e _ => Nat.mul_pos (p e) (q e)),?_⟩
  intro x u y v
  have j := dvd_prod_of_mem D (show (x,y) ∈ V ×ˢ V from mem_product.mpr ⟨u,v⟩)
  exact ⟨(r (x,y)).enlarge (dvd_trans (dvd_mul_right _ _) j),
    (s (x,y)).enlarge (dvd_trans (dvd_mul_left _ _) j)⟩

lemma affine_value {f : ℚ[X]} (p : f.natDegree=1) (x : ℚ) :
    f.eval x = f.leadingCoeff*x+f.eval 0 := by
  obtain ⟨a,h,b,rfl⟩ := natDegree_eq_one.mp p
  rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree (by rw [natDegree_C,natDegree_C_mul h,natDegree_X];decide)),
    leadingCoeff_C_mul_X]
  simp

#print axioms Allows.enlarge
#print axioms common
#print axioms affine_value
end
end SigmaCurve

/-! A prime pair is forced even among representations by two arbitrary integers greater than one. No primality of the translated pair is required. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {c : ℕ → Frame} {s : ℕ → ℚ[X]} {i j : ℕ}

lemma forced {q a x b : ℕ} (p : q.Prime) (r : a.Prime) (l : 1 < x)
    (m : 1 < b) (w : b*x^2=a*q^2) : x=q ∧ b=a := by
  obtain ⟨s,g,h⟩ := Nat.exists_prime_and_dvd l.ne'
  have v : s^2 ∣ a*q^2 := w ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) b
  have e : s ∣ q := by
    have d := (g.dvd_mul.mp (dvd_trans (dvd_pow_self s (by decide : 2≠0)) v))
    rcases d with k|k
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq g r).mp k
      rw [pow_two s] at v
      exact g.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left g.pos v)
    · exact g.dvd_of_dvd_pow k
  obtain rfl := (Nat.prime_dvd_prime_iff_eq g p).mp e
  obtain ⟨j,rfl⟩ := h
  rw [mul_pow,mul_comm (s^2),←mul_assoc] at w
  have z := Nat.eq_of_mul_eq_mul_right (pow_pos g.pos 2) w
  have t : b=a := ((Nat.dvd_prime r).mp ⟨j^2,z.symm⟩).resolve_left m.ne'
  subst b
  rw [mul_assoc] at w
  have u := Nat.eq_of_mul_eq_mul_left r.pos w
  exact ⟨(pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2≠0)).mp
    (by rw [mul_pow,mul_comm (s^2)];exact u),rfl⟩

lemma int_point {x : ℚ} {a : ℕ} {k : ℤ}
    (h : 1 < x) (w : x=(a:ℚ)+k) : ∃ n : ℕ, 1 < n ∧ x=n := by
  have p : x=((a:ℤ)+k:ℤ) := by push_cast;exact w
  have t : 1 < (a:ℤ)+k := by rw [p] at h;exact_mod_cast h
  refine ⟨((a:ℤ)+k).toNat,by omega,?_⟩
  rw [p]
  exact_mod_cast (show (a:ℤ)+k=(((a:ℤ)+k).toNat:ℤ) by omega)

lemma translated {u : Ultrafilter ℕ} {f : ℚ[X]} {w : ℚ} {d : ℕ}
    (r : Rises f) (e : Allows f w d) {x a : ℕ → ℕ}
    (v : Tendsto (fun i => (x i:ℚ)) (u : Filter ℕ) atTop)
    (h : ∀ᶠ n in (u : Filter ℕ), f.eval (x n:ℚ)=a n)
    {y : ℤ} (m : (d:ℤ) ∣ y) :
    ∀ᶠ n in (u : Filter ℕ), ∃ b : ℕ, 1 < b ∧ f.eval ((x n:ℚ)+w*y)=b := by
  have t := r.limit.comp (tendsto_atTop_add_const_right _ (w*y) v)
  filter_upwards [h,t.eventually (eventually_gt_atTop 1)] with i hi l
  obtain ⟨k,z⟩ := e (x i) y m
  exact int_point l (z.trans (by rw [hi]))

#print axioms forced
#print axioms int_point
#print axioms translated
end
end SigmaCurve

/-! A fixed nonzero step cannot support arbitrarily long progressions whose prime entries tend to infinity. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {c : ℕ → Frame} {s : ℕ → ℚ[X]} {i j : ℕ}

lemma color {u : Ultrafilter ℕ} (x : ℕ → ℕ) {d : ℕ} (p : 0 < d) :
    ∃ b : Fin d, ∀ᶠ n in (u : Filter ℕ), x n % d = b.val := by
  apply Ultrafilter.eventually_exists_iff.mp
  exact Eventually.of_forall fun i => ⟨⟨_,Nat.mod_lt (x i) p⟩,rfl⟩

lemma progression {u : Ultrafilter ℕ} {x : ℕ → ℕ} {h : ℤ}
    (v : Tendsto (fun n => (x n:ℚ)) (u : Filter ℕ) atTop)
    (a : ∀ t : ℕ, ∀ᶠ n in (u : Filter ℕ),
      ∃ q : ℕ, q.Prime ∧ (x n:ℚ)+(t:ℚ)*h=q) : h = 0 := by
  by_contra e
  obtain ⟨p,l,b⟩ := Nat.exists_infinite_primes (h.natAbs+1)
  let : Fact p.Prime := ⟨b⟩
  have w : (h : ZMod p) ≠ 0 := by
    intro g
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd h p).mp g
    have k : p ∣ h.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr z
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr e) l k
  obtain ⟨r,y⟩ := color (u:=u) x b.pos
  let d : ZMod p := -(r.val:ZMod p)/(h:ZMod p)
  let t := d.val
  have k : (t:ZMod p) * (h:ZMod p) = -r.val := by
    unfold t
    rw [ZMod.natCast_zmod_val]
    exact div_mul_cancel₀ _ w
  have m := tendsto_atTop_add_const_right _ ((t:ℚ)*h) v
  obtain ⟨n,f,⟨q,qpr,s⟩,g⟩ :=
    (y.and ((a t).and (m.eventually (eventually_gt_atTop (p:ℚ))))).exists
  have i : (x n:ℤ)+(t:ℤ)*h=q := by exact_mod_cast s
  have j := congrArg (Int.cast : ℤ → ZMod p) i
  push_cast at j
  have r' : (x n:ZMod p)=r.val := by rw [←ZMod.natCast_mod (x n) p,f]
  rw [r',k,add_neg_cancel] at j
  have z := (Nat.prime_dvd_prime_iff_eq b qpr).mp ((ZMod.natCast_eq_zero_iff q p).mp j.symm)
  change (p:ℚ) < (x n:ℚ)+(t:ℚ)*h at g
  rw [s,z] at g
  exact g.false

#print axioms color
#print axioms progression
end
end SigmaCurve

/-! A stream retains prime values indexed by the sample and the time. Its recurrence forces the polynomial identities along every fixed finite window. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {c : ℕ → Frame} {s : ℕ → ℚ[X]} {i j k d : ℕ}
variable {u : Ultrafilter ℕ} {V : Finset Frame}

def At (C : Frame) (z : ℚ) (q a : ℕ) : Prop :=
  C.1.eval z=q ∧ C.2.eval z=a

lemma At.head {C : Frame} {z : ℚ} {q a : ℕ} (r : At C z q a) :
    (Frame.head C).eval z=(a:ℚ)*q^2 := by
  rw [Frame.head,eval_mul,eval_pow,r.1,r.2]

lemma At.next {C : Frame} {z : ℚ} {q a : ℕ} (r : At C z q a) :
    (Frame.next C).eval z=((a:ℚ)+1)*((q:ℚ)^2+q+1)-1 := by
  simp only [Frame.next,eval_sub,eval_mul,eval_add,eval_pow,eval_one,r.1,r.2]

structure Stream (u : Ultrafilter ℕ) (V : Finset Frame) (c : ℕ → Frame) (s : ℕ → ℚ[X]) where
  z : ℕ → ℕ → ℕ
  a : ℕ → ℕ → ℕ
  q : ℕ → ℕ → ℕ
  member : ∀ i, c i ∈ V
  marked : ∀ i, (c i).1=X ∨ (c i).2=X
  top : ∀ i, Tendsto (fun n => (z i n:ℚ)) (u : Filter ℕ) atTop
  large : ∀ i, Tendsto (fun n => (q i n:ℚ)) (u : Filter ℕ) atTop ∧
    Tendsto (fun n => (a i n:ℚ)) (u : Filter ℕ) atTop
  prime : ∀ i, ∀ᶠ n in (u : Filter ℕ), (q i n).Prime ∧ (a i n).Prime
  row : ∀ i, ∀ᶠ n in (u : Filter ℕ), At (c i) (z i n) (q i n) (a i n)
  move : ∀ i, ∀ᶠ n in (u : Filter ℕ), (s i).eval (z i n:ℚ) = z (i+1) n
  jump : ∀ i, ∀ᶠ n in (u : Filter ℕ),
    a (i+1) n*q (i+1) n^2+1=(a i n+1)*(q i n^2+q i n+1)

namespace Stream
variable (w : Stream u V c s)

def cut (m : ℕ) :
    Stream u V (fun i => c (m+i)) (fun i => s (m+i)) where
  z i := w.z (m+i)
  a i := w.a (m+i)
  q i := w.q (m+i)
  member i := w.member (m+i)
  marked i := w.marked (m+i)
  top i := w.top (m+i)
  large i := w.large (m+i)
  prime i := w.prime (m+i)
  row i := w.row (m+i)
  move i := w.move (m+i)
  jump i := w.jump (m+i)

include w

lemma route : Route c s := by
  constructor
  · intro i
    exact ⟨rises_of_limit (w.top i) ((w.large i).1.congr' ((w.row i).mono fun _ b => b.1.symm)),
      rises_of_limit (w.top i) ((w.large i).2.congr' ((w.row i).mono fun _ b => b.2.symm))⟩
  · intro i
    exact rises_of_limit (w.top i) ((w.top (i+1)).congr' ((w.move i).mono fun _ b => b.symm))
  · intro i
    apply identity (w.top i)
    filter_upwards [w.row i,w.row (i+1),w.move i,w.jump i] with n a b e h
    rw [eval_comp,e,b.head,a.next,eq_sub_iff_add_eq]
    exact_mod_cast h

end Stream

#print axioms At.head
#print axioms At.next
#print axioms Stream.route
end
end SigmaCurve

/-! Repeated endpoint data give an actual constant integer shift on the sample. Strict increase of the state rules out zero. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {c : ℕ → Frame} {s : ℕ → ℚ[X]} {i j k d : ℕ}
variable {u : Ultrafilter ℕ} {V : Finset Frame}

namespace Stream
variable (w : Stream u V c s)

def state (i n : ℕ) := w.a i n * w.q i n ^ 2

lemma grow (i : ℕ) :
    ∀ᶠ n in (u : Filter ℕ), w.state i n < w.state (i+1) n := by
  filter_upwards [w.prime i,w.jump i] with n h m
  unfold state
  nlinarith [h.1.pos]

lemma increase (i j : ℕ) (p : 0 < j) :
    ∀ᶠ n in (u : Filter ℕ), w.state i n < w.state (i+j) n := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj : j=0
    · subst j
      exact w.grow i
    filter_upwards [ih (by omega),w.grow (i+j)] with n h l
    exact h.trans l

include w

lemma repeat_color (hd : 0 < d) :
    ∃ i j : ℕ, 0 < j ∧ c (i+j)=c i ∧
    ∀ᶠ n in (u : Filter ℕ), (d:ℤ) ∣ (w.z (i+j) n:ℤ)-w.z i n := by
  choose r e using fun i => color (u:=u) (w.z i) hd
  let v (i : ℕ) : V × Fin d := (⟨c i,w.member i⟩,r i)
  have a : ∃ i k, i < k ∧ v i=v k := by
    obtain ⟨i,k,h,b⟩ := Finite.exists_ne_map_eq_of_infinite v
    rcases lt_or_gt_of_ne h with z|z
    · exact ⟨i,k,z,b⟩
    · exact ⟨k,i,z,b.symm⟩
  obtain ⟨i,k,l,m⟩ := a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l.le
  have x : c (i+j)=c i := congrArg (fun a => a.1.val) m.symm
  have y : r (i+j)=r i := congrArg Prod.snd m.symm
  refine ⟨i,j,by omega,x,?_⟩
  filter_upwards [e i,e (i+j)] with n b h
  apply Int.modEq_iff_dvd.mp
  change (w.z i n:ℤ) % (d:ℤ) = (w.z (i+j) n:ℤ) % (d:ℤ)
  exact_mod_cast (show w.z i n % d = w.z (i+j) n % d by rw [b,h,y])

lemma intercept (r : Stable c s) (i j : ℕ) :
    ∃ b : ℚ, ∀ᶠ n in (u : Filter ℕ),
      (w.z (i+j) n:ℚ) = scale s i j*(w.z i n:ℚ)+b := by
  induction j with
  | zero => exact ⟨0,Eventually.of_forall fun n => by simp [scale]⟩
  | succ j ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨(s (i+j)).leadingCoeff*b+(s (i+j)).eval 0,?_⟩
    filter_upwards [h,w.move (i+j)] with n u v
    rw [scale,←Nat.add_assoc,←v,affine_value (r.linear _),u]
    ring

end Stream

#print axioms Stream.grow
#print axioms Stream.increase
#print axioms Stream.repeat_color
#print axioms Stream.intercept
end
end SigmaCurve

/-! At a repeated frame and parameter residue the shift is a fixed nonzero multiple of the common modulus. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {c : ℕ → Frame} {s : ℕ → ℚ[X]} {i j k d : ℕ}
variable {u : Ultrafilter ℕ} {V : Finset Frame}

namespace Stream
variable (w : Stream u V c s)

include w
lemma period (r : Stable c s) (hd : 0 < d) :
    ∃ i j : ℕ, ∃ h : ℤ, h ≠ 0 ∧ (d:ℤ) ∣ h ∧ c (i+j)=c i ∧
    ∀ᶠ n in (u : Filter ℕ), (w.z (i+j) n:ℚ) = (w.z i n:ℚ)+h := by
  obtain ⟨i,j,l,m,f⟩ := w.repeat_color hd
  obtain ⟨b,g⟩ := w.intercept r i j
  rw [r.loop m] at g
  obtain ⟨n,a,y,o,x,e⟩ :=
    ((w.row i).and ((w.row (i+j)).and ((w.increase i j l).and (f.and g)))).exists
  let h := (w.z (i+j) n:ℤ)-w.z i n
  have p : h≠0 := by
    intro q
    have t : w.z (i+j) n=w.z i n := by unfold h at q;omega
    rw [m,t] at y
    have v := y.head.symm.trans a.head
    have k : w.state (i+j) n=w.state i n := by unfold state;exact_mod_cast v
    exact o.ne k.symm
  have t : (h:ℚ) = b := by unfold h;rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,e];ring
  refine ⟨i,j,h,p,x,m,?_⟩
  filter_upwards [g] with k y
  rw [y,one_mul,t]

end Stream

#print axioms Stream.period
end
end SigmaCurve

/-! Apply one translation at the start of a word. All later parameters are translated by the accumulated slopes and have integral coordinates. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {c : ℕ → Frame} {s : ℕ → ℚ[X]} {i j k d : ℕ}
variable {u : Ultrafilter ℕ} {V : Finset Frame}

namespace Stream
variable (w : Stream u V c s)

def spot (i k : ℕ) (h : ℤ) (n : ℕ) : ℚ :=
  (w.z (i+k) n:ℚ)+scale s i k*h

lemma realize (r : Stable c s) (e : Compatible V d) {h : ℤ} (m : (d:ℤ) ∣ h)
    (i k : ℕ) : ∀ᶠ n in (u : Filter ℕ), ∃ x b : ℕ, 1 < x ∧ 1 < b ∧
      At (c (i+k)) (w.spot i k h n) x b := by
  obtain ⟨f,g⟩ := e _ (w.member i) _ (w.member (i+k))
  rw [←r.determined i k] at f g
  have x := translated (r.good (i+k)).1 f (w.top (i+k))
    (a:=w.q (i+k)) ((w.row (i+k)).mono fun _ a => a.1) m
  have y := translated (r.good (i+k)).2 g (w.top (i+k))
    (a:=w.a (i+k)) ((w.row (i+k)).mono fun _ a => a.2) m
  filter_upwards [x,y] with n a b
  obtain ⟨p,l,u⟩ := a
  obtain ⟨q,t,v⟩ := b
  exact ⟨p,q,l,t,u,v⟩

lemma shift (r : Stable c s) (h : ℤ) (i k : ℕ) :
    ∀ᶠ n in (u : Filter ℕ),
      (Frame.head (c (i+(k+1)))).eval (w.spot i (k+1) h n)=
      (Frame.next (c (i+k))).eval (w.spot i k h n) := by
  filter_upwards [w.move (i+k)] with n g
  rw [←r.step (i+k),eval_comp,←Nat.add_assoc]
  congr 1
  unfold spot
  rw [scale,←Nat.add_assoc,←g,affine_value (r.linear (i+k)) ((w.z (i+k) n:ℚ)+scale s i k*h),
    affine_value (r.linear (i+k)) (w.z (i+k) n:ℚ)]
  ring

end Stream

#print axioms Stream.realize
#print axioms Stream.shift
end
end SigmaCurve

/-! A translated prime pair matching at one time must keep matching at every subsequent time, by factorization at the actual output. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {c : ℕ → Frame} {s : ℕ → ℚ[X]} {i j k d : ℕ}
variable {u : Ultrafilter ℕ} {V : Finset Frame}

namespace Stream
variable (w : Stream u V c s)

def Match (i j : ℕ) (h : ℤ) : Prop :=
  ∀ᶠ n in (u : Filter ℕ), At (c i) ((w.z i n:ℚ)+h) (w.q j n) (w.a j n)

lemma propagate (r : Stable c s) (e : Compatible V d) {h : ℤ} (m : (d:ℤ) ∣ h)
    (t : w.Match i j h) (k : ℕ) :
    ∀ᶠ n in (u : Filter ℕ), At (c (i+k)) (w.spot i k h n) (w.q (j+k) n) (w.a (j+k) n) := by
  induction k with
  | zero => simpa only [Match,Nat.add_zero,spot,scale,one_mul] using t
  | succ k ih =>
    filter_upwards [ih,w.prime (j+k+1),w.jump (j+k),w.realize r e m i (k+1),w.shift r h i k]
      with n a p l g u
    obtain ⟨x,b,xp,bp,t⟩ := g
    rw [t.head,a.next,eq_sub_iff_add_eq] at u
    have f : b*x^2+1=(w.a (j+k) n+1)*(w.q (j+k) n^2+w.q (j+k) n+1) := by
      exact_mod_cast u
    obtain ⟨v,z⟩ := forced p.1 p.2 xp bp (Nat.add_right_cancel (f.trans l.symm))
    rwa [v,z] at t

lemma lap (r : Stable c s) (e : Compatible V d) {h : ℤ} (m : (d:ℤ) ∣ h)
    (b : c (i+k)=c i) (g : ∀ᶠ n in (u : Filter ℕ), (w.z (i+k) n:ℚ) = (w.z i n:ℚ)+h)
    (t : ℕ) : w.Match i (i+t*k) ((t:ℤ)*h) := by
  induction t with
  | zero => simpa [Match] using w.row i
  | succ t ih =>
    have j := w.propagate r e (dvd_mul_of_dvd_right m _) ih k
    unfold Match
    rw [Nat.succ_mul,←Nat.add_assoc]
    filter_upwards [j,g] with n v z
    unfold spot at v
    rw [r.loop b,one_mul,b,z] at v
    convert v using 1
    push_cast
    ring

end Stream

#print axioms Stream.propagate
#print axioms Stream.lap
end
end SigmaCurve

/-! A return would give prime progressions of arbitrary length with a fixed nonzero step. A tail of minimum degree always admits such a return. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {c : ℕ → Frame} {s : ℕ → ℚ[X]} {i j k d : ℕ}
variable {u : Ultrafilter ℕ} {V : Finset Frame}

namespace Stream
variable (w : Stream u V c s)

include w

lemma stable_false (r : Stable c s) : False := by
  obtain ⟨d,v,e⟩ := common V
  obtain ⟨i,j,h,p,m,b,g⟩ := w.period r v
  apply p
  apply progression (w.top i)
  intro t
  have z := w.lap r e m b g t
  unfold Match at z
  filter_upwards [z,w.prime (i+t*j)] with n l y
  rcases w.marked i with f|f
  · refine ⟨_,y.1,?_⟩
    have a := l.1
    simpa only [f,eval_X,Int.cast_mul,Int.cast_natCast] using a
  · refine ⟨_,y.2,?_⟩
    have a := l.2
    simpa only [f,eval_X,Int.cast_mul,Int.cast_natCast] using a

theorem impossible : False := by
  obtain ⟨m,h⟩ := w.route.tail
  apply (w.cut m).stable_false
  exact ⟨(w.cut m).route,fun i => (h i).1,fun i => (h i).2⟩

end Stream

#print axioms Stream.stable_false
#print axioms Stream.impossible
end
end SigmaCurve

/-! Track the smaller prime by a finite collection of polynomial pairs. A second finite collection prescribes possible polynomial changes of parameter. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {c : ℕ → Frame} {s : ℕ → ℚ[X]} {i j k d : ℕ}
variable {u : Ultrafilter ℕ} {V : Finset Frame}
variable {E : Finset ℚ[X]}

def Chart (V : Finset Frame) (q a : ℕ) : Prop :=
  ∃ f ∈ V, (f.1=X ∨ f.2=X) ∧ At f (min q a) q a

def Link (E : Finset ℚ[X]) (x y : ℕ) : Prop :=
  ∃ f ∈ E, f.eval (x:ℚ)=y

structure Track (V : Finset Frame) (E : Finset ℚ[X]) (k T : ℕ) (q a : ℕ → ℕ) : Prop where
  points : ∀ i ≤ k, (q i).Prime ∧ (a i).Prime ∧ T < q i ∧ T < a i ∧ Chart V (q i) (a i)
  rows : ∀ i < k, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1) ∧
    Link E (min (q i) (a i)) (min (q (i+1)) (a (i+1)))

lemma hold {α : Type} (F : Finset α) (P : α → ℕ → Prop)
    (h : ∀ᶠ n in (u : Filter ℕ), ∃ p ∈ F, P p n) :
    ∃ p ∈ F, ∀ᶠ n in (u : Filter ℕ), P p n := by
  have b : ∀ᶠ n in (u : Filter ℕ), ∃ p : F, P p n := by
    filter_upwards [h] with n t
    obtain ⟨f,e,v⟩ := t
    exact ⟨⟨f,e⟩,v⟩
  obtain ⟨p,z⟩ := Ultrafilter.eventually_exists_iff.mp b
  exact ⟨p,p.property,z⟩

lemma keep_chart {q a : ℕ → ℕ}
    (h : ∀ᶠ n in (u : Filter ℕ), Chart V (q n) (a n)) :
    ∃ f ∈ V, (f.1=X ∨ f.2=X) ∧
      ∀ᶠ n in (u : Filter ℕ), At f (min (q n) (a n)) (q n) (a n) := by
  obtain ⟨p,w,b⟩ := hold V (fun f n => (f.1=X ∨ f.2=X) ∧
      At f (min (q n) (a n)) (q n) (a n)) h
  obtain ⟨_,v,_⟩ := b.exists
  exact ⟨p,w,v,b.mono fun _ t => t.2⟩

lemma big {a : ℕ → ℕ} (p : (u : Filter ℕ) ≤ atTop)
    (w : ∀ᶠ n in (u : Filter ℕ), n < a n) :
    Tendsto (fun n => (a n:ℚ)) (u : Filter ℕ) atTop := by
  have h : Tendsto a (u : Filter ℕ) atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [w,(eventually_ge_atTop b).filter_mono p] with n l g
    exact g.trans l.le
  exact tendsto_natCast_atTop_atTop.comp h

#print axioms hold
#print axioms keep_chart
#print axioms big
end
end SigmaCurve

/-! The prime chain lengths attainable with fixed finite sets of vertex charts and edge polynomials are bounded once both primes exceed a fixed threshold. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {c : ℕ → Frame} {s : ℕ → ℚ[X]} {i j k d : ℕ}
variable {u : Ultrafilter ℕ} {V : Finset Frame}
variable {E : Finset ℚ[X]}

lemma long_track {q a : ℕ → ℕ → ℕ}
    (t : ∀ n, Track V E n n (q n) (a n)) : False := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have l : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let z (i n : ℕ) := min (q n i) (a n i)
  have p (i : ℕ) : ∀ᶠ n in (u : Filter ℕ), (q n i).Prime ∧ (a n i).Prime ∧
      n < q n i ∧ n < a n i ∧ Chart V (q n i) (a n i) :=
    ((eventually_ge_atTop i).filter_mono l).mono fun n h => (t n).points i h
  have r (i : ℕ) : ∀ᶠ n in (u : Filter ℕ),
      a n (i+1)*q n (i+1)^2+1=(a n i+1)*(q n i^2+q n i+1) ∧
        Link E (z i n) (z (i+1) n) :=
    ((eventually_gt_atTop i).filter_mono l).mono fun n h => (t n).rows i h
  choose C e f g using fun i => keep_chart (u:=u) (q:=fun n => q n i)
    (a:=fun n => a n i) (V:=V) ((p i).mono fun _ b => b.2.2.2.2)
  choose S _ w using fun i => hold (u:=u) E
    (fun F n => F.eval (z i n:ℚ)=z (i+1) n) ((r i).mono fun _ b => b.2)
  let W : Stream u V C S := {
    z := z
    q := fun i n => q n i
    a := fun i n => a n i
    member := e
    marked := f
    top := fun i => big l ((p i).mono fun _ b => lt_min b.2.2.1 b.2.2.2.1)
    large := fun i => ⟨big l ((p i).mono fun _ b => b.2.2.1),
      big l ((p i).mono fun _ b => b.2.2.2.1)⟩
    prime := fun i => (p i).mono fun _ b => ⟨b.1,b.2.1⟩
    row := by simpa only [z,Nat.cast_min] using g
    move := w
    jump := fun i => (r i).mono fun _ b => b.1
  }
  exact W.impossible

theorem bounded (V : Finset Frame) (E : Finset ℚ[X]) :
    ∃ k : ℕ, 0 < k ∧ ∀ q a : ℕ → ℕ, ¬Track V E k k q a := by
  by_contra! h
  choose q a r using fun n => h (n+1) (Nat.succ_pos n)
  apply long_track (V:=V) (E:=E) (q:=q) (a:=a)
  intro n
  refine ⟨fun i hi => ?_, fun i hi => (r n).rows i (by omega)⟩
  obtain ⟨p,b,l,m,e⟩ := (r n).points i (by omega)
  exact ⟨p,b,by omega,by omega,e⟩

#print axioms long_track
#print axioms bounded
end
end SigmaCurve

/-! Uniformly clear the denominators of a fixed rational polynomial, including evaluations at arbitrary integers. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d : ℕ} {f g : ℚ[X]}

abbrev upZ : ℤ[X] →+* ℚ[X] := mapRingHom (Int.castRingHom ℚ)

lemma up_eval (p : ℤ[X]) (x : ℤ) :
    (upZ p).eval (x:ℚ)=((p.eval x:ℤ):ℚ) :=
  eval_map_apply (Int.castRingHom ℚ) x

lemma clear (p : ℚ[X]) :
    ∃ d : ℕ, 0 < d ∧ ∃ q : ℤ[X], upZ q=C (d:ℚ)*p := by
  induction p using Polynomial.induction_on' with
  | add f g h k =>
    obtain ⟨a,v,r,s⟩ := h
    obtain ⟨b,w,t,u⟩ := k
    refine ⟨a*b,Nat.mul_pos v w,C (b:ℤ)*r+C (a:ℤ)*t,?_⟩
    have z (m : ℕ) : upZ (C (m:ℤ))=C (m:ℚ) := by simp [upZ]
    rw [map_add,map_mul,map_mul,z,z,s,u,Nat.cast_mul,map_mul]
    ring
  | monomial n c =>
    refine ⟨c.den,c.den_pos,C c.num*X^n,?_⟩
    rw [←C_mul_X_pow_eq_monomial,←mul_assoc,←map_mul,c.den_mul_eq_num]
    simp [upZ]

lemma cleared (p : ℚ[X]) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : ℕ, ∃ k : ℤ, (d:ℚ)*p.eval (x:ℚ)=k := by
  obtain ⟨d,h,q,v⟩ := clear p
  refine ⟨d,h,fun x => ⟨q.eval x,?_⟩⟩
  rw [←up_eval q (x:ℤ),v,eval_C_mul,Int.cast_natCast]

lemma up_inj : Function.Injective upZ :=
  Polynomial.map_injective _ (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)

#print axioms up_eval
#print axioms clear
#print axioms cleared
#print axioms up_inj
end
end SigmaCurve

/-! If a reduced rational function takes an integer value at an integer, its polynomial denominator there is bounded by a constant depending only on the function. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d : ℕ} {f g : ℚ[X]}

lemma escape (h : 0 < f.natDegree) (M : ℚ) :
    ∀ᶠ x : ℕ in atTop, M < |f.eval (x:ℚ)| := by
  have v := natDegree_pos_iff_degree_pos.mp h
  rcases le_total 0 f.leadingCoeff with b|b
  · have t := (tendsto_atTop_of_leadingCoeff_nonneg f v b).comp
      (tendsto_natCast_atTop_atTop (R:=ℚ))
    exact (t.eventually (eventually_gt_atTop M)).mono fun _ g => g.trans_le (le_abs_self _)
  · have t := (tendsto_atBot_of_leadingCoeff_nonpos f v b).comp
      (tendsto_natCast_atTop_atTop (R:=ℚ))
    filter_upwards [t.eventually (eventually_lt_atBot (-M))] with x e
    change f.eval (x:ℚ) < -M at e
    exact lt_of_lt_of_le (by linarith : M < -f.eval (x:ℚ)) (neg_le_abs _)

lemma size_of_multiple {b t : ℚ} {w : ℤ} (p : 0 < b) (h : (w:ℚ)*t=b) : |t| ≤ b := by
  have u : w≠0 := by
    rintro rfl
    rw [Int.cast_zero,zero_mul] at h
    exact p.ne h
  have m : (1:ℚ) ≤ |(w:ℚ)| := by exact_mod_cast (show (1:ℤ) ≤ |w| by have := abs_pos.mpr u;omega)
  calc
    _ ≤ |(w:ℚ)| * |t| := le_mul_of_one_le_left (abs_nonneg _) m
    _ = b := by rw [←abs_mul,h,abs_of_pos p]

lemma bezout (e : IsCoprime f g) :
    ∃ b : ℚ, ∀ x y : ℕ, f.eval (x:ℚ)=g.eval (x:ℚ)*y → |g.eval (x:ℚ)| ≤ b := by
  obtain ⟨p,q,m⟩ := e
  obtain ⟨u,h,r⟩ := cleared p
  obtain ⟨v,k,s⟩ := cleared q
  refine ⟨(u:ℚ)*v,fun x y a => ?_⟩
  obtain ⟨i,l⟩ := r x
  obtain ⟨j,z⟩ := s x
  have t := congrArg (eval (x:ℚ)) m
  rw [eval_add,eval_mul,eval_mul,a,eval_one] at t
  apply size_of_multiple (w:=i*v*y+j*u) (by positivity)
  push_cast
  rw [←l,←z]
  linear_combination (u:ℚ)*v*t

#print axioms escape
#print axioms size_of_multiple
#print axioms bezout
end
end SigmaCurve

/-! For a finite list of rational functions, a fixed list of polynomial branches contains all integral points past one threshold. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d : ℕ} {f g : ℚ[X]}

abbrev Fr := RatFunc ℚ
abbrev inc : ℚ[X] →+* Fr := algebraMap ℚ[X] Fr

def regular (z : Fr) : ℚ[X] := z.num*C (z.denom.coeff 0)⁻¹

lemma branch (z : Fr) : ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
    z.num.eval (x:ℚ)=z.denom.eval (x:ℚ)*y → (regular z).eval (x:ℚ)=y := by
  rcases Nat.eq_zero_or_pos z.denom.natDegree with h|h
  · have p := eq_C_of_natDegree_eq_zero h
    have m : z.denom.coeff 0≠0 := by
      intro e
      exact z.denom_ne_zero (p.trans (by rw [e,map_zero]))
    refine Eventually.of_forall fun x y a => ?_
    rw [regular,eval_mul,eval_C,a]
    rw [p,eval_C,coeff_C_zero]
    field_simp
  obtain ⟨b,l⟩ := bezout z.isCoprime_num_denom
  filter_upwards [escape h b] with x e
  exact fun y a => (e.not_ge (l x y a)).elim

lemma branch_list (S : Finset Fr) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, ∀ z ∈ S, z.num.eval (x:ℚ)=z.denom.eval (x:ℚ)*y →
      Link (S.image regular) x y := by
  have h : ∀ᶠ x : ℕ in atTop, ∀ z : S, ∀ y : ℕ,
      z.val.num.eval (x:ℚ)=z.val.denom.eval (x:ℚ)*y → (regular z).eval (x:ℚ)=y :=
    eventually_all.mpr fun z => branch z
  filter_upwards [h] with x b
  exact fun y z a e => ⟨regular z,mem_image_of_mem _ a,b ⟨z,a⟩ y e⟩

lemma cross {z : Fr} (q : inc f/inc g=z) (h : g≠0) :
    f*z.denom=z.num*g := by
  apply RatFunc.algebraMap_injective ℚ
  have p := q.trans z.num_div_denom.symm
  rw [map_mul,map_mul]
  exact (div_eq_div_iff (RatFunc.algebraMap_ne_zero h)
    (RatFunc.algebraMap_ne_zero z.denom_ne_zero)).mp p

lemma specialize {z : Fr} (q : inc f/inc g=z) (h : g≠0)
    (b : g.eval (x:ℚ)≠0) (e : f.eval (x:ℚ)=g.eval (x:ℚ)*y) :
    z.num.eval (x:ℚ)=z.denom.eval (x:ℚ)*y := by
  have t := congrArg (eval (x:ℚ)) (cross q h)
  rw [eval_mul,eval_mul,e] at t
  apply mul_right_cancel₀ b
  rw [←t]
  ring

#print axioms branch
#print axioms branch_list
#print axioms cross
#print axioms specialize
end
end SigmaCurve

/-! Clear a linear relation against a fixed plane equation. The degree bound in the first variable depends only on the equation and the two width bounds. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d B N p : ℕ} {f g : ℚ[X]}

abbrev Plane := Polynomial (ℤ[X])

def zeroAt (P : Plane) (x y : ℕ) : Prop :=
  (P.map (evalRingHom (x:ℤ))).eval (y:ℤ)=0

def curve (P : Plane) : Fr[X] := P.map (inc.comp upZ)

lemma curve_ne {P : Plane} (h : P ≠ 0) : curve P ≠ 0 :=
  (Polynomial.map_ne_zero_iff (f:=inc.comp upZ) ((RatFunc.algebraMap_injective ℚ).comp up_inj)).mpr h

def along (P : Plane) (f g : ℚ[X]) : ℚ[X] :=
  ∑ i ∈ range (P.natDegree+1), upZ (P.coeff i)*f^i*g^(P.natDegree-i)

def cost (P : Plane) :=
  ((range (P.natDegree+1)).sup (fun i => (P.coeff i).natDegree))+P.natDegree*40

lemma along_degree (P : Plane) (a : f.natDegree ≤ 40) (b : g.natDegree ≤ 40) :
    (along P f g).natDegree ≤ cost P := by
  apply natDegree_sum_le_of_forall_le
  intro i t
  have h := le_sup (f:=fun j => (P.coeff j).natDegree) t
  have w := (show (upZ (P.coeff i)).natDegree ≤ (P.coeff i).natDegree from natDegree_map_le)
  have z := mem_range.mp t
  refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
  rw [natDegree_pow,natDegree_pow]
  unfold cost
  have r := Nat.mul_le_mul_left i a
  have s := Nat.mul_le_mul_left (P.natDegree-i) b
  omega

lemma along_value {K : Type} [Field K] (P : Plane) (v : ℚ[X] →+* K) (u : K)
    (e : v f=v g*u) :
    v (along P f g) = (P.map (v.comp upZ)).eval u*(v g)^P.natDegree := by
  rw [along,map_sum,eval_map,eval₂_eq_sum_range,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i t
  have b : i ≤ P.natDegree := Nat.le_of_lt_succ (mem_range.mp t)
  rw [map_mul,map_mul,map_pow,map_pow,e,mul_pow,RingHom.comp_apply,
    show (v g)^P.natDegree = (v g)^i*(v g)^(P.natDegree-i) by rw [←pow_add,Nat.add_sub_of_le b]]
  ring

#print axioms curve_ne
#print axioms along_degree
#print axioms along_value
end
end SigmaCurve

/-! A common relation over many inputs gives a root over the rational function field. Any other relation is detected by a bounded degree polynomial in the input. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d B N p : ℕ} {f g : ℚ[X]}

variable {P : Plane}

lemma cast_point (h : zeroAt P x y) :
    (P.map ((evalRingHom (x:ℚ)).comp upZ)).eval (y:ℚ)=0 := by
  have e : (evalRingHom (x:ℚ)).comp upZ =
      (Int.castRingHom ℚ).comp (evalRingHom (x:ℤ)) := by
    apply RingHom.ext
    intro p
    change (upZ p).eval (x:ℚ)=((p.eval (x:ℤ):ℤ):ℚ)
    simpa only [Int.cast_natCast] using up_eval p x
  rw [e,←Polynomial.map_map]
  have j := eval_map_apply (p:=(P.map (evalRingHom (x:ℤ)))) (Int.castRingHom ℚ) (y:ℤ)
  unfold zeroAt at h
  rw [h,map_zero] at j
  simpa only [Int.coe_castRingHom,Int.cast_natCast] using j

lemma along_zero (h : zeroAt P x y) (e : f.eval (x:ℚ)=g.eval (x:ℚ)*y) :
    (along P f g).eval (x:ℚ)=0 := by
  have v := along_value (f:=f) (g:=g) P (evalRingHom (x:ℚ)) (y:ℚ) e
  rw [cast_point h,zero_mul] at v
  exact v

def options (P : Plane) := (curve P).roots.toFinset

def charts (P : Plane) := (options P).image regular

lemma along_root (a : P≠0) (h : g≠0) (z : along P f g=0) :
    inc f / inc g ∈ options P := by
  have b : inc g ≠ 0 := RatFunc.algebraMap_ne_zero h
  have v := along_value (f:=f) (g:=g) P inc (inc f/inc g)
    (by rw [mul_div_cancel₀ _ b])
  rw [z,map_zero] at v
  exact Multiset.mem_toFinset.mpr ((mem_roots (curve_ne a)).mpr
    ((mul_eq_zero.mp v.symm).resolve_right (pow_ne_zero _ b)))

lemma either_chart (a : P≠0) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, ∀ f g : ℚ[X], along P f g=0 →
    f.eval (x:ℚ)=g.eval (x:ℚ)*y → g.eval (x:ℚ)=0 ∨ Link (charts P) x y := by
  filter_upwards [branch_list (options P)] with x v
  intro y f g z e
  by_cases b : g.eval (x:ℚ)=0
  · exact Or.inl b
  have h : g≠0 := by rintro rfl;exact b eval_zero
  exact Or.inr (v y _ (along_root a h z) (specialize rfl h b e))

#print axioms cast_point
#print axioms along_zero
#print axioms along_root
#print axioms either_chart
end
end SigmaCurve

/-! Reduce each column by the monic product of its evaluation points, even when some points repeat. The Vandermonde determinant records all common prime factors. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n p : ℕ}
def weight (n : ℕ) := n*(n-1)/2

lemma reduce (hn : 0< n) (t : Fin n → ℤ) (F : ℤ[X]) :
    ∃ G : ℤ[X],G.natDegree< n ∧ ∀ i, G.eval (t i)=F.eval (t i) := by
  let H := ∏ i, (X-C (t i))
  have m : H.Monic := monic_prod_X_sub_C _ _
  have d : H.degree=n := by
    rw [degree_eq_natDegree m.ne_zero]
    unfold H
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  refine ⟨F %ₘ H,?_,fun i => ?_⟩
  · have b := degree_modByMonic_lt F m
    rw [d] at b
    by_cases z : F %ₘ H=0
    · simpa [z] using hn
    exact (natDegree_lt_iff_degree_lt z).mpr b
  have z : H.eval (t i)=0 := by
    unfold H
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  have e := congrArg (eval (t i)) (modByMonic_add_div F H)
  simpa [z] using e

lemma van (t : Fin n → ℤ) (h : ∀ i,(p:ℤ)∣t i) :
    (p:ℤ)^(weight n)∣(vandermonde t).det := by
  choose u e using h
  have k : vandermonde t=Matrix.of
      (fun i j : Fin n => (p:ℤ)^j.val * vandermonde u i j) := by
    ext i j
    simp [vandermonde_apply,e,mul_pow]
  rw [k,det_mul_row,Finset.prod_pow_eq_pow_sum]
  have z : (∑ i : Fin n,i.val)=weight n :=
    (Fin.sum_univ_eq_sum_range id n).trans (sum_range_id n)
  rw [z]
  exact dvd_mul_right _ _

lemma evaluation (hn : 0< n) (t : Fin n → ℤ) (h : ∀ i,(p:ℤ)∣t i) (F : Fin n → ℤ[X]) :
    (p:ℤ)^(weight n)∣(Matrix.of fun i j => (F j).eval (t i)).det := by
  choose G d e using fun j => reduce hn t (F j)
  let A := Matrix.of fun i j : Fin n => (G j).coeff i.val
  have k : (Matrix.of fun i j => (F j).eval (t i))=vandermonde t*A := by
    ext i j
    rw [of_apply,←e j i,eval_eq_sum_range' (d j),←Fin.sum_univ_eq_sum_range,mul_apply]
    apply sum_congr rfl
    intro l _
    simp [A,vandermonde_apply,mul_comm]
  rw [k,det_mul]
  exact dvd_mul_of_dvd_left (van t h) _

#print axioms reduce
#print axioms van
#print axioms evaluation
end
end SigmaArc

/-! A single residue class on a polynomial graph gives a large prime power in every evaluation determinant, even if the graph is only known modulo that power. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n p : ℕ}
lemma transfer {d : ℕ} {A B : Matrix ι ι ℤ}
    (e : ∀ i j,(d:ℤ)∣A i j-B i j) (w : (d:ℤ)∣B.det) : (d:ℤ)∣A.det := by
  let f := Int.castRingHom (ZMod d)
  have m : f.mapMatrix A=f.mapMatrix B := by
    ext i j
    change (A i j : ZMod d)=B i j
    have q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (e i j)
    rwa [Int.cast_sub,sub_eq_zero] at q
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change f A.det=0
  rw [f.map_det,m,←f.map_det]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr w

theorem local_det (hn : 0< Fintype.card ι) (M : Matrix ι ι ℤ)
    (t : ι → ℤ) (r : ℤ) (F : ι → ℤ[X]) (h : ∀ i,(p:ℤ)∣t i-r)
    (e : ∀ i j,(p:ℤ)^(weight (Fintype.card ι))∣M i j-(F j).eval (t i)) :
    (p:ℤ)^(weight (Fintype.card ι))∣M.det := by
  let A : Matrix ι ι ℤ := Matrix.of fun i j => (F j).eval (t i)
  have w : (p:ℤ)^(weight (Fintype.card ι))∣A.det := by
    let f := (Fintype.equivFin ι).symm
    have z := evaluation hn (fun i => t (f i)-r) (fun i => h (f i))
      (fun j => (F (f j)).comp (X+C r))
    have y : (Matrix.of fun i j =>
        ((F (f j)).comp (X+C r)).eval (t (f i)-r))=A.submatrix f f := by
      ext i j
      simp [A,eval_comp]
    rw [y,det_submatrix_equiv_self] at z
    exact z
  rw [←Nat.cast_pow] at e w ⊢
  exact transfer e w

#print axioms transfer
#print axioms local_det
end
end SigmaArc

/-! The real absolute value of a determinant is controlled by the product of individual column bounds, with the factorial accounting for permutations. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

lemma compare_products {α R : Type} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {s : Finset α} {f g : α → R}
    (u : ∀ i∈s,0≤ f i) (v : ∀ i∈s,f i≤ g i) :
    ∏ i∈s,f i≤ ∏ i∈s,g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h e =>
    rw [prod_insert h,prod_insert h]
    have a := u i (mem_insert_self ..)
    have b := v i (mem_insert_self ..)
    have k : ∀ j∈s,0≤ f j := fun _ t => u _ (mem_insert_of_mem t)
    exact mul_le_mul b (e k (fun _ t => v _ (mem_insert_of_mem t)))
      (Finset.prod_nonneg k) (a.trans b)

#print axioms compare_products

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n p : ℕ}
lemma arch {B : ℕ} (M : Matrix ι ι ℤ) (w : ι → ℕ)
    (h : ∀ i j, |M i j|≤(B:ℤ)^w j) :
    |M.det|≤((Fintype.card ι).factorial:ℤ)*(B:ℤ)^(∑ j,w j) := by
  have z (s : Equiv.Perm ι) : |((s.sign:ℤˣ):ℤ)|=1 := by
    rcases Int.units_eq_one_or s.sign with e|e <;> simp [e]
  rw [det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  have m : ∑ _s : Equiv.Perm ι, (B:ℤ)^(∑ j,w j) =
      ((Fintype.card ι).factorial:ℤ)*(B:ℤ)^(∑ j,w j) := by simp [Fintype.card_perm]
  rw [←m]
  apply sum_le_sum
  intro s _
  rw [abs_mul,Int.cast_id,z,one_mul,abs_prod,←Finset.prod_pow_eq_pow_sum]
  exact compare_products (fun _ _ => abs_nonneg _) (fun j _ => h (s j) j)

theorem force {B : ℕ} (M : Matrix ι ι ℤ) (w : ι → ℕ)
    (h : ∀ i j, |M i j|≤(B:ℤ)^w j) (hb : 1< B)
    (c : (Fintype.card ι).factorial< B) (s : B^22≤ p)
    (v : (∑ j,w j)<22*weight (Fintype.card ι))
    (e : (p:ℤ)^(weight (Fintype.card ι))∣M.det) : M.det=0 := by
  by_contra n
  have b : 1<(B:ℤ) := by omega
  have q : |M.det|<(p:ℤ)^(weight (Fintype.card ι)) := by
    calc
      _ ≤ _ := arch M w h
      _ < (B:ℤ)*(B:ℤ)^(∑ j,w j) :=
        mul_lt_mul_of_pos_right (by exact_mod_cast c) (by positivity)
      _ = (B:ℤ)^((∑ j,w j)+1) := (pow_succ' _ _).symm
      _ ≤ (B:ℤ)^(22*weight (Fintype.card ι)) := pow_le_pow_right₀ b.le v
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast s) _
  have d := Int.le_of_dvd (abs_pos.mpr n) ((dvd_abs _ _).mpr e)
  exact q.not_ge d

#print axioms arch
#print axioms force
end
end SigmaArc

/-! A coordinate on a common residue class is tracked to arbitrary fixed precision by a polynomial in the local parameter. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {α : Type} {n m p B : ℕ} {t x y : α → ℤ}
def Trace (p : ℕ) (t x : α → ℤ) : Prop :=
  ∀ n : ℕ, ∃ F : ℤ[X],∀ i,(F.eval (t i)) ≡ x i [ZMOD (p:ℤ)^n]

namespace Trace

lemma param (p : ℕ) (t : α → ℤ) : Trace p t t :=
  fun _ => ⟨X,by intro;rw [eval_X]⟩

lemma const (p : ℕ) (t : α → ℤ) (c : ℤ) : Trace p t (fun _ => c) :=
  fun _ => ⟨C c,by intro;rw [eval_C]⟩

lemma add (a : Trace p t x) (b : Trace p t y) : Trace p t (fun i => x i+y i) := by
  intro n
  obtain ⟨F,h⟩ := a n
  obtain ⟨G,k⟩ := b n
  exact ⟨F+G,fun i => by rw [eval_add];exact (h i).add (k i)⟩

lemma sub (a : Trace p t x) (b : Trace p t y) : Trace p t (fun i => x i-y i) := by
  intro n
  obtain ⟨F,h⟩ := a n
  obtain ⟨G,k⟩ := b n
  exact ⟨F-G,fun i => by rw [eval_sub];exact (h i).sub (k i)⟩

lemma mul (a : Trace p t x) (b : Trace p t y) : Trace p t (fun i => x i*y i) := by
  intro n
  obtain ⟨F,h⟩ := a n
  obtain ⟨G,k⟩ := b n
  exact ⟨F*G,fun i => by rw [eval_mul];exact (h i).mul (k i)⟩

lemma power (a : Trace p t x) (m : ℕ) : Trace p t (fun i => x i^m) := by
  intro n
  obtain ⟨F,h⟩ := a n
  exact ⟨F^m,fun i => by rw [eval_pow];exact (h i).pow m⟩

lemma pull {β : Type} (a : Trace p t x) (f : β → α) :
    Trace p (t ∘ f) (x ∘ f) := by
  intro n
  obtain ⟨F,h⟩ := a n
  exact ⟨F,fun i => h (f i)⟩

end Trace

#print axioms Trace.param
#print axioms Trace.const
#print axioms Trace.add
#print axioms Trace.sub
#print axioms Trace.mul
#print axioms Trace.power
#print axioms Trace.pull
end
end SigmaArc

/-! Rectangular monomial sets, with their exact weight and the divisibility of every square minor. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {α : Type} {n m p B : ℕ} {t x y : α → ℤ}
abbrev Slots (n m : ℕ) := Fin n × Fin m

def cost (u v : ℕ) (j : Slots n m) : ℕ := u*j.1.val+v*j.2.val

lemma cost_sum (u v n m : ℕ) :
    (∑ j : Slots n m,cost u v j)=u*m*weight n+v*n*weight m := by
  have w (k : ℕ) : (∑ i : Fin k,i.val)=weight k :=
    (Fin.sum_univ_eq_sum_range id k).trans (sum_range_id k)
  rw [Fintype.sum_prod_type]
  simp only [cost,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,←Finset.mul_sum,w]
  ring

def sample (x y : α → ℤ) (f : Slots n m → α) : Matrix (Slots n m) (Slots n m) ℤ :=
  Matrix.of fun i j => x (f i)^j.1.val*y (f i)^j.2.val

lemma sample_dvd {r : ℤ} (a : Trace p t x) (b : Trace p t y)
    (c : ∀ i,(p:ℤ)∣t i-r) (h : 0< n*m) (f : Slots n m → α) :
    (p:ℤ)^(weight (Fintype.card (Slots n m)))∣(sample x y f).det := by
  let l := weight (Fintype.card (Slots n m))
  have g (j : Slots n m) := ((a.power j.1.val).mul (b.power j.2.val)) l
  choose F w using g
  refine local_det (by simpa [Slots] using h) _ (t ∘ f) r F (fun i => c (f i)) ?_
  exact fun i j => (w j (f i)).dvd

lemma sample_le {u v : ℕ} (a : ∀ i,|x i|≤(B:ℤ)^u)
    (b : ∀ i,|y i|≤(B:ℤ)^v) (f : Slots n m → α) (i j : Slots n m) :
    |sample x y f i j|≤(B:ℤ)^(cost u v j) := by
  unfold sample cost
  rw [of_apply,abs_mul,abs_pow,abs_pow,pow_add,pow_mul,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (a (f i)) _)
    (pow_le_pow_left₀ (abs_nonneg _) (b (f i)) _) (by positivity) (by positivity)

#print axioms cost_sum
#print axioms sample_dvd
#print axioms sample_le
end
end SigmaArc

/-! Two column widths for the quintic box. The hypotheses permit parameters of cubic height and the inequalities have slack after the factorial cost. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {α : Type} {n m p B : ℕ} {t x y : α → ℤ}
def Vanish (n m : ℕ) (x y : α → ℤ) : Prop :=
  ∀ f : Slots n m → α,(sample x y f).det=0

structure Patch (B p : ℕ) (t : α → ℤ) : Prop where
  large : 1< B
  fact : Nat.factorial 120< B
  size : B^22≤ p
  same : ∃ r : ℤ,∀ i,(p:ℤ)∣t i-r

lemma Patch.test (s : Patch B p t) (a : Trace p t x) (b : Trace p t y)
    {u v : ℕ} (w : ∀ i,|x i|≤(B:ℤ)^u) (z : ∀ i,|y i|≤(B:ℤ)^v)
    (pos : 0< n*m) (lim : n*m≤120) (coeff : u*m*weight n+v*n*weight m<22*weight (n*m)) :
    Vanish n m x y := by
  intro f
  obtain ⟨_,k⟩ := s.same
  have d : Fintype.card (Slots n m)=n*m := by simp [Slots]
  refine force _ _ (sample_le w z f) s.large ?_ s.size ?_ (sample_dvd a b k pos f)
  · rw [d]
    exact (Nat.factorial_le lim).trans_lt s.fact
  rw [d,cost_sum]
  exact coeff

theorem Patch.small (s : Patch B p t) (a : Trace p t x) (b : Trace p t y)
    (w : ∀ i,|x i|≤(B:ℤ)^42) (z : ∀ i,|y i|≤(B:ℤ)^75) :
    Vanish 40 2 x y :=
  s.test a b w z (by decide) (by decide) (by decide)

#print axioms Patch.test
#print axioms Patch.small
end
end SigmaArc

/-! Choose at most one row per column to span the entire row space. Padding allows a square determinant even at smaller rank. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {ι α E : Type} [Fintype ι] [DecidableEq ι] [Field E]
omit [DecidableEq ι] in
lemma rows [Fintype α] [Nonempty α] (M : α → ι → E) :
    ∃ f : ι → α, ∀ a : α, ∃ c : ι → E, ∀ j, ∑ i,c i*M (f i) j=M a j := by
  obtain ⟨κ,g,inj,h,lin⟩ := exists_linearIndependent' E M
  let _ := Fintype.ofInjective g inj
  have b : Fintype.card κ≤ Fintype.card ι := by
    simpa [Module.finrank_pi] using lin.fintype_card_le_finrank
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le b
  let f := Function.extend u g (fun _ => Classical.arbitrary α)
  refine ⟨f,fun a => ?_⟩
  have e : M a∈Submodule.span E (Set.range (M ∘ f)) := by
    have sub : Set.range (M ∘ g)⊆Set.range (M ∘ f) := by
      rintro _ ⟨i,rfl⟩
      exact ⟨u i,by simp [f,u.injective.extend_apply]⟩
    apply Submodule.span_mono sub
    rw [h]
    exact Submodule.subset_span (Set.mem_range_self a)
  obtain ⟨c,k⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp e
  exact ⟨c,fun j => by simpa [Finset.sum_apply] using congrFun k j⟩

#print axioms rows
end
end SigmaArc

/-! Choose a derivative that witnesses a simple root after specialization. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

abbrev Param (d : ℕ) := MvPolynomial (Fin d) ℤ
abbrev Family (d : ℕ) := Polynomial (Param d)
def spec (Q : Family d) (w : Fin d → ℤ) := Q.map (eval w)
def value (Q : Family d) (w : Fin d → ℤ) (x : ℤ) := (spec Q w).eval x
def slope (Q : Family d) (w : Fin d → ℤ) (x : ℤ) := (spec Q w).derivative.eval x

def Simple (Q : Family d) (w : Fin d → ℤ) (x : ℤ) :=
  value Q w x=0 ∧ slope Q w x≠0

lemma derivatives (Q : Family d) :
    ∃ A : Finset (Family d), ∀ w x, spec Q w≠0 → value Q w x=0 →
      ∃ P∈A,Simple P w x := by
  induction h : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases hn : Q.natDegree=0
    · refine ⟨∅,?_⟩
      intro w x ne z
      have m : (spec Q w).natDegree=0 :=
        Nat.eq_zero_of_le_zero ((Polynomial.natDegree_map_le).trans_eq hn)
      have eq := Polynomial.eq_C_of_natDegree_eq_zero m
      unfold value at z
      rw [eq,Polynomial.eval_C] at z
      exact (ne (eq.trans (by rw [z,map_zero]))).elim
    obtain ⟨A,b⟩ := ih _ ((Polynomial.natDegree_derivative_lt hn).trans_eq h)
      Q.derivative rfl
    refine ⟨insert Q A,?_⟩
    intro w x ne z
    by_cases a : slope Q w x=0
    · have nz : (spec Q w).natDegree≠0 := by
        intro m
        have eq := Polynomial.eq_C_of_natDegree_eq_zero m
        unfold value at z
        rw [eq,Polynomial.eval_C] at z
        exact ne (eq.trans (by rw [z,map_zero]))
      have v : spec Q.derivative w=(spec Q w).derivative := (Polynomial.derivative_map ..).symm
      obtain ⟨P,pa,g⟩ := b w x (v ▸ (Polynomial.derivative_ne_zero.mpr nz))
        (by rw [value,v];exact a)
      exact ⟨P,mem_insert_of_mem pa,g⟩
    exact ⟨Q,mem_insert_self ..,z,a⟩

#print axioms derivatives
end
end SigmaLinear

/-! Specialization of the chosen equation and its derivative commutes with reduction. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def residue (Q : Family d) (u : Fin d → ZMod p) :=
  Q.map ((eval u).comp (MvPolynomial.map (Int.castRingHom (ZMod p))))

variable {w : Fin d → ℤ} {u : Fin d → ZMod p} {x : ℤ} {v : ZMod p}
lemma reduce_spec (Q : Family d) (h : ∀ i,(w i:ZMod p)=u i) :
    (spec Q w).map (Int.castRingHom (ZMod p))=residue Q u := by
  rw [spec,Polynomial.map_map,residue]
  congr 1
  apply RingHom.ext
  intro f
  have e : Int.castRingHom (ZMod p) ∘ w=u := funext h
  rw [RingHom.comp_apply,map_eval,e]
  rfl

lemma reduce_pair (Q : Family d) (h : ∀ i,(w i:ZMod p)=u i) (s : (x:ZMod p)=v) :
    (value Q w x:ZMod p)=(residue Q u).eval v ∧
    (slope Q w x:ZMod p)=(residue Q u).derivative.eval v := by
  rw [←reduce_spec Q h,←s,Polynomial.derivative_map]
  exact ⟨(Polynomial.eval_map_apply (p:=spec Q w) (Int.castRingHom (ZMod p)) x).symm,
    (Polynomial.eval_map_apply (p:=(spec Q w).derivative) (Int.castRingHom (ZMod p)) x).symm⟩

lemma newton (P : Polynomial ℤ) (u x c : ℤ) (y : P.eval x=0)
    (j : (p:ℤ) ∣ 1-c*P.derivative.eval x)
    (h : (p:ℤ)^(t+1) ∣ u-x) :
    (p:ℤ)^(t+1+1) ∣ u-c*P.eval u-x := by
  obtain ⟨b,e⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add x (u-x)
  rw [y,add_zero,add_sub_cancel] at e
  have v : (p:ℤ)∣u-x := (dvd_pow_self (p:ℤ) (Nat.succ_ne_zero _)).trans h
  have k : (p:ℤ)∣(1-c*P.derivative.eval x)-c*b*(u-x) :=
    dvd_sub j (dvd_mul_of_dvd_right v _)
  rw [pow_succ,←e]
  rw [show u-c*(b*(u-x)^2+P.derivative.eval x*(u-x))-x=
    (u-x)*((1-c*P.derivative.eval x)-c*b*(u-x)) by ring]
  exact mul_dvd_mul h k

#print axioms reduce_spec
#print axioms reduce_pair
#print axioms newton
end
end SigmaLinear

/-! Uniform Newton approximation on a residue class without divisions in the approximating polynomial. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

theorem lift [Fact p.Prime] (Q : Family d) (u : Fin d → ZMod p) (v : ZMod p)
    (nv : (residue Q u).derivative.eval v≠0) (t : ℕ) :
    ∃ F : Param d, ∀ (w : Fin d → ℤ) (x : ℤ), (∀ i,(w i:ZMod p)=u i) →
      (x:ZMod p)=v → value Q w x=0 → (p:ℤ)^(t+1) ∣ eval w F-x := by
  induction t with
  | zero =>
    obtain ⟨c,h⟩ := ZMod.intCast_surjective v
    refine ⟨C c,fun w x _ e _ => ?_⟩
    rw [Nat.zero_add,pow_one,eval_C,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,h,e,sub_self]
  | succ t ih =>
    obtain ⟨F,f⟩ := ih
    obtain ⟨c,h⟩ := ZMod.intCast_surjective ((residue Q u).derivative.eval v)⁻¹
    refine ⟨F-C c*Q.eval F,?_⟩
    intro w x a b z
    rw [map_sub,map_mul,eval_C,←Polynomial.eval_map_apply]
    apply newton (spec Q w) _ x c z _ (f w x a b z)
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_one,Int.cast_mul,h,
      show (((spec Q w).derivative.eval x:ℤ):ZMod p)=(residue Q u).derivative.eval v from
        (reduce_pair Q a b).2,inv_mul_cancel₀ nv,sub_self]

#print axioms lift
end
end SigmaLinear

/-! A polynomial bound for the nonzero derivatives used to choose the modulus. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def Box (m : ℕ) (x : I → ℤ) := ∀ i,|x i|≤(m:ℤ)

lemma add_cost {u v : ℤ} (e : 1< m) (a : u.natAbs≤ m^r) (b : v.natAbs≤ m^t) :
    (u+v).natAbs≤ m^(max r t+1) := by
  rw [pow_succ]
  have p := a.trans (Nat.pow_le_pow_right (by omega : 0< m) (le_max_left _ t))
  have q := b.trans (Nat.pow_le_pow_right (by omega : 0< m) (le_max_right r _))
  exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add p q).trans
    (by rw [←mul_two];exact Nat.mul_le_mul_left _ e))

lemma box_abs {w : I → ℤ} (b : Box m w) (i : I) : (w i).natAbs≤ m := by
  rw [←Int.ofNat_le,Int.natCast_natAbs]
  exact b i

lemma param_cost (F : Param d) :
    ∃ k : ℕ, ∀ {m w}, 1< m → Box m w → (eval w F).natAbs≤ m^k := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs,?_⟩
    intro m w g _
    rw [eval_C]
    exact (Nat.lt_pow_self g).le
  | add f g ih jh =>
    obtain ⟨a,t⟩ := ih
    obtain ⟨b,u⟩ := jh
    refine ⟨max a b+1,?_⟩
    intro m w h l
    rw [map_add]
    exact add_cost h (t h l) (u h l)
  | mul_X f i ih =>
    obtain ⟨a,t⟩ := ih
    refine ⟨a+1,?_⟩
    intro m w h l
    rw [map_mul,eval_X,Int.natAbs_mul,pow_succ]
    exact Nat.mul_le_mul (t h l) (box_abs l _)

lemma value_cost (Q : Family d) :
    ∃ k : ℕ, ∀ {m w x}, 1< m → Box m w → |x|≤(m:ℤ) → (value Q w x).natAbs≤ m^k := by
  induction Q using Polynomial.induction_on' with
  | add f g ih jh =>
    obtain ⟨a,t⟩ := ih
    obtain ⟨b,u⟩ := jh
    refine ⟨max a b+1,?_⟩
    intro m w x h l r
    simp only [value,spec,Polynomial.map_add,Polynomial.eval_add]
    exact add_cost h (t h l r) (u h l r)
  | monomial n f =>
    obtain ⟨a,t⟩ := param_cost f
    refine ⟨a+n,?_⟩
    intro m w x h l r
    have v : x.natAbs≤ m := by rwa [←Int.ofNat_le,Int.natCast_natAbs]
    rw [value,spec,Polynomial.map_monomial,Polynomial.eval_monomial,Int.natAbs_mul,
      Int.natAbs_pow,pow_add]
    exact Nat.mul_le_mul (t h l) (Nat.pow_le_pow_left v _)

lemma slope_cost (A : Finset (Family d)) :
    ∃ k : ℕ, ∀ {m w x Q}, Q∈A → 1< m → Box m w → |x|≤(m:ℤ) →
      (slope Q w x).natAbs≤ m^k := by
  choose k g using fun Q : Family d => value_cost Q.derivative
  refine ⟨A.sup k,?_⟩
  intro m w x Q h e b u
  rw [slope,spec,Polynomial.derivative_map]
  exact (g Q e b u).trans (Nat.pow_le_pow_right (by omega) (le_sup h))

#print axioms add_cost
#print axioms box_abs
#print axioms param_cost
#print axioms value_cost
#print axioms slope_cost
end
end SigmaLinear

/-! A short list of candidate primes suffices even when a point is singular after some reductions. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def Batch (s : Finset ℕ) (b k : ℕ) :=
  s.card=k ∧ ∀ p∈s, p.Prime ∧ b< p ∧ p≤2^k*b

lemma batch (k : ℕ) (hp : 0< b) : ∃ s : Finset ℕ, Batch s b k := by
  induction k with
  | zero => exact ⟨∅,card_empty,by simp⟩
  | succ k ih =>
    obtain ⟨s,c,g⟩ := ih
    obtain ⟨p,u,e,y⟩ := Nat.exists_prime_lt_and_le_two_mul (2^k*b) (by positivity)
    have ne : p∉s := fun h => (not_le.mpr e) (g p h).2.2
    have q : 2^(k+1)*b=2*(2^k*b) := by rw [pow_succ];ring
    refine ⟨insert p s,(card_insert_of_notMem ne).trans (congrArg Nat.succ c),?_⟩
    intro a l
    rw [q]
    rcases mem_insert.mp l with rfl|h
    · exact ⟨u,(Nat.le_mul_of_pos_left _ (by positivity : 0<2^k)).trans_lt e,y⟩
    obtain ⟨z,v,f⟩ := g a h
    exact ⟨z,v,f.trans (Nat.le_mul_of_pos_left _ (by decide))⟩

lemma prime_divisors (s : Finset ℕ)
    (h : ∀ p∈s,p.Prime) (v : ∀ p∈s,p∣n) : (∏ p∈s,p)∣n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s ne ih =>
    rw [prod_insert ne]
    have g : ∀ q∈s,q.Prime := fun q y => h q (mem_insert_of_mem y)
    have co : p.Coprime (∏ q∈s,q) := Nat.Coprime.prod_right fun q y =>
      (Nat.coprime_primes (h p (mem_insert_self ..)) (g q y)).mpr
        (fun e => ne (e ▸ y))
    exact co.mul_dvd_of_dvd_of_dvd (v p (mem_insert_self ..))
      (ih g fun q y => v q (mem_insert_of_mem y))

lemma avoid {s : Finset ℕ} (t : Batch s b (k+1)) (g : 1< b) (u : 0< n) (l : n≤ b^k) :
    ∃ p∈s,¬p∣n := by
  by_contra! bad
  have h := Nat.le_of_dvd u (prime_divisors s (fun p a => (t.2 p a).1) bad)
  have z := SigmaArc.compare_products (s:=s) (f:=fun _ => b) (g:=fun p => p)
    (fun _ _ => Nat.zero_le _) (fun p a => (t.2 p a).2.1.le)
  rw [prod_const,t.1] at z
  exact not_lt_of_ge (z.trans (h.trans l)) (Nat.pow_lt_pow_right g (Nat.lt_succ_self _))

#print axioms batch
#print axioms prime_divisors
#print axioms avoid
end
end SigmaLinear

/-! Lift an implicit second coordinate and count points on residue classes. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators
open SigmaLinear (Param Family spec value slope Simple residue)
variable {α : Type} {p d : ℕ} {t f : α → ℤ}

lemma Trace.limit (e : ∀ n : ℕ,∃ F : α → ℤ,Trace p t F ∧
    ∀ j,(p:ℤ)^n∣F j-f j) : Trace p t f := by
  intro n
  obtain ⟨F,u,v⟩ := e n
  obtain ⟨P,h⟩ := u n
  exact ⟨P,fun j => (h j).trans (Int.modEq_iff_dvd.mpr (v j)).symm⟩

lemma trace_eval {W : α → Fin d → ℤ} (h : ∀ i,Trace p t (fun j => W j i))
    (P : Param d) : Trace p t (fun j => MvPolynomial.eval (W j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using Trace.const p t a
  | add a b u v => simpa only [map_add] using u.add v
  | mul_X a i u => simpa only [map_mul,MvPolynomial.eval_X] using u.mul (h i)

lemma implicit_trace [Fact p.Prime] {W : α → Fin d → ℤ} (Q : Family d)
    (h : ∀ i,Trace p t (fun j => W j i))
    (r : Fin d → ZMod p) (s : ZMod p)
    (k : ∀ j i,(W j i:ZMod p)=r i)
    (b : ∀ j,(f j:ZMod p)=s) (e : ∀ j,value Q (W j) (f j)=0)
    (n : (residue Q r).derivative.eval s≠0) : Trace p t f := by
  apply Trace.limit
  intro m
  obtain ⟨F,a⟩ := SigmaLinear.lift Q r s n m
  refine ⟨_,trace_eval h F,fun j => ?_⟩
  exact (pow_dvd_pow _ (Nat.le_succ _)).trans (a _ _ (k j) (b j) (e j))

lemma cover_count {β : Type} (s : Finset α) (T : Finset β)
    (R : α → β → Prop) (m : ℕ) (h : ∀ i∈s,∃ j∈T,R i j)
    (e : ∀ j∈T,∀ u : Finset α,u⊆s → (∀ i∈u,R i j) → u.card≤ m) :
    s.card≤ T.card*m := by
  let f (j : β) := s.filter (fun i => R i j)
  have inc : s⊆T.biUnion f := by
    intro i a
    obtain ⟨j,b,c⟩ := h i a
    exact mem_biUnion.mpr ⟨j,b,mem_filter.mpr ⟨a,c⟩⟩
  exact (card_le_card inc).trans (card_biUnion_le_card_mul _ _ _
    fun j k => e j k _ (filter_subset _ _) (fun _ p => (mem_filter.mp p).2))

#print axioms Trace.limit
#print axioms trace_eval
#print axioms implicit_trace
#print axioms cover_count
end
end SigmaArc

/-! Choose spanning rows once. A singular determinant on these rows gives one simultaneous dependence valid throughout the packet. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d B N p : ℕ} {f g : ℚ[X]}
open SigmaArc (Slots Vanish sample Patch Trace cover_count)
variable {α : Type} {P : Plane}

lemma matrix_kernel [Fintype α] [Nonempty α] {a b : α → ℤ} (h : Vanish 40 2 a b) :
    ∃ v : Slots 40 2 → ℚ, v≠0 ∧ ∀ k,
      ∑ j,(a k:ℚ)^j.1.val * (b k:ℚ)^j.2.val * v j = 0 := by
  let M (k : α) (j : Slots 40 2) := (a k:ℚ)^j.1.val * (b k:ℚ)^j.2.val
  obtain ⟨e,w⟩ := SigmaArc.rows M
  let A : Matrix (Slots 40 2) (Slots 40 2) ℚ := Matrix.of fun i j => M (e i) j
  have t : A.det=0 := by
    have s : (Int.castRingHom ℚ).mapMatrix (sample a b e) = A := by
      ext i j
      simp [sample,A,M]
    rw [←s,←RingHom.map_det,h e,map_zero]
  obtain ⟨v,f,r⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr t
  refine ⟨v,f,fun k => ?_⟩
  obtain ⟨c,l⟩ := w k
  change ∑ j,M k j*v j=0
  simp_rw [←l,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [←Finset.mul_sum]
  exact mul_eq_zero_of_right _ (show ∑ j,A i j*v j=0 from congrFun r i)

def col (v : Slots 40 2 → ℚ) (j : Fin 2) : ℚ[X] :=
  ∑ i : Fin 40, C (v (i,j))*X^i.val

lemma col_read (v : Slots 40 2 → ℚ) (i : Fin 40) (j : Fin 2) :
    (col v j).coeff i.val=v (i,j) := by
  unfold col
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Fin.val_inj]
  simp

lemma col_deg (v : Slots 40 2 → ℚ) (j : Fin 2) : (col v j).natDegree ≤ 40 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_pow,natDegree_X];omega)

#print axioms matrix_kernel
#print axioms col_read
#print axioms col_deg
end
end SigmaCurve

/-! Collect rectangular monomials in the two columns of the second variable. The resulting equation is linear in that variable. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d B N p : ℕ} {f g : ℚ[X]}
open SigmaArc (Slots Vanish sample Patch Trace cover_count)
variable {α : Type} {P : Plane}

lemma row_value {v : Slots 40 2 → ℚ} {a b : ℚ}
    (h : ∑ j,a^j.1.val*b^j.2.val*v j=0) : (col v 0).eval a+(col v 1).eval a*b=0 := by
  have e : ∑ j : Fin 2,(col v j).eval a*b^j.val=0 := by
    rw [←h,Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro j _
    unfold col
    rw [eval_finsetSum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul,eval_C,eval_pow,eval_X]
    ring
  simpa only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] using e

theorem relation [Fintype α] [Nonempty α] {a b : α → ℕ}
    (h : Vanish 40 2 (fun i => (a i:ℤ)) (fun i => (b i:ℤ))) :
    ∃ f g : ℚ[X], (f≠0 ∨ g≠0) ∧ f.natDegree≤40 ∧ g.natDegree≤40 ∧
      ∀ i, f.eval (a i:ℚ)=g.eval (a i:ℚ)*b i := by
  obtain ⟨v,n,m⟩ := matrix_kernel h
  refine ⟨-col v 0,col v 1,?_,by rw [natDegree_neg];exact col_deg _ _,col_deg _ _,?_⟩
  · by_contra! l
    have t : col v 0=0 := neg_eq_zero.mp l.1
    apply n
    funext j
    obtain ⟨i,k⟩ := j
    rw [←col_read v i k]
    fin_cases k
    · simp [t]
    · simp [l.2]
  intro i
  have w := row_value (v:=v) (a:=(a i:ℚ)) (b:=(b i:ℚ))
    (by simpa only [Int.cast_natCast] using m i)
  rw [eval_neg]
  linear_combination -w

#print axioms row_value
#print axioms relation
end
end SigmaCurve

/-! Outside the polynomial charts a linear relation on a packet forces all first coordinates into a bounded set of roots. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d B N p : ℕ} {f g : ℚ[X]}
open SigmaArc (Slots Vanish sample Patch Trace cover_count)
variable {α : Type} {P : Plane}

def fiber (P : Plane) (x : ℕ) := P.map (evalRingHom (x:ℤ))

structure Missing (P : Plane) (x y : ℕ) : Prop where
  point : zeroAt P x y
  proper : fiber P x ≠ 0
  away : ∀ f g : ℚ[X], along P f g=0 → f.eval (x:ℚ)=g.eval (x:ℚ)*y → g.eval (x:ℚ)=0

lemma fibers (h : P≠0) : ∀ᶠ x : ℕ in atTop, fiber P x≠0 := by
  obtain ⟨b,k⟩ := P.leadingCoeff.roots.toFinset.finite_toSet.bddAbove
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℤ)).eventually (eventually_gt_atTop b)]
    with x q
  intro e
  have w := congrArg (fun f : ℤ[X] => f.coeff P.natDegree) e
  change (P.map (evalRingHom (x:ℤ))).coeff _=(0:ℤ[X]).coeff _ at w
  rw [coeff_map,coeff_natDegree,coeff_zero] at w
  have m := Multiset.mem_toFinset.mpr ((mem_roots (leadingCoeff_ne_zero.mpr h)).mpr
    (show IsRoot P.leadingCoeff (x:ℤ) from w))
  exact q.not_ge (k m)

lemma missing (h : P≠0) : ∀ᶠ x : ℕ in atTop, ∀ y, zeroAt P x y →
    ¬Link (charts P) x y → Missing P x y := by
  filter_upwards [fibers h,either_chart h] with x u v
  exact fun y l b => ⟨l,u,fun f g z e => (v y f g z e).resolve_right b⟩

lemma constraint {a b : α → ℕ} [Fintype α] [Nonempty α] (v : ∀ i, Missing P (a i) (b i))
    (h : Vanish 40 2 (fun i => (a i:ℤ)) (fun i => (b i:ℤ))) :
    ∃ R : ℚ[X], R≠0 ∧ R.natDegree ≤ cost P+40 ∧ ∀ i, R.eval (a i:ℚ)=0 := by
  obtain ⟨f,g,l,u,w,t⟩ := relation h
  by_cases p : along P f g=0
  · by_cases q : g=0
    · refine ⟨f,l.resolve_right (not_not.mpr q),by omega,fun i => ?_⟩
      rw [t i,q,eval_zero,zero_mul]
    exact ⟨g,q,by omega,fun i => (v i).away f g p (t i)⟩
  exact ⟨_,p,(along_degree P u w).trans (Nat.le_add_right _ _),
    fun i => along_zero (v i).point (t i)⟩

#print axioms fibers
#print axioms missing
#print axioms constraint
end
end SigmaCurve

/-! Bound the number of exceptional pairs, first by the degree in the second variable, then by the number of possible inputs. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d B N p : ℕ} {f g : ℚ[X]}
open SigmaArc (Slots Vanish sample Patch Trace cover_count)
variable {α : Type} {P : Plane}
variable {T : Finset (ℕ × ℕ)}

lemma over_one {x : ℚ} (m : ∀ z∈T, Missing P z.1 z.2)
    (h : ∀ z∈T, (z.1:ℚ)=x) : T.card ≤ P.natDegree := by
  rcases T.eq_empty_or_nonempty with e|⟨z,a⟩
  · simp [e]
  have v (w : ℕ × ℕ) (j : w∈T) : w.1=z.1 := by
    exact_mod_cast (h w j).trans (h z a).symm
  let F := fiber P z.1
  have u : T.card ≤ F.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun w => (w.2:ℤ))
    · intro w b
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots (m z a).proper).mpr
      have l := (m w b).point
      rwa [v w b] at l
    intro i p j q e
    exact Prod.ext ((v i p).trans (v j q).symm) (by exact_mod_cast (show (i.2:ℤ)=j.2 from e))
  exact u.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans natDegree_map_le))

def packetPrice (P : Plane) := (cost P+40)*P.natDegree

lemma packet_bound (m : ∀ z∈T, Missing P z.1 z.2)
    (h : Vanish 40 2 (fun z : T => (z.val.1:ℤ)) (fun z : T => (z.val.2:ℤ))) :
    T.card ≤ packetPrice P := by
  rcases T.eq_empty_or_nonempty with e|g
  · simp [e]
  have : Nonempty T := g.to_subtype
  obtain ⟨R,p,u,l⟩ := constraint (a:=fun z : T => z.val.1) (b:=fun z : T => z.val.2)
    (P:=P) (fun z => m _ z.property) h
  have v := (Multiset.toFinset_card_le R.roots).trans ((Polynomial.card_roots' R).trans u)
  refine le_trans (cover_count T R.roots.toFinset (fun z t => (z.1:ℚ)=t)
    P.natDegree ?_ ?_) (Nat.mul_le_mul_right _ v)
  · intro i a
    exact ⟨_,Multiset.mem_toFinset.mpr ((mem_roots p).mpr
      (show IsRoot R (i.1:ℚ) from l ⟨i,a⟩)),rfl⟩
  exact fun _ _ _ k e => over_one (fun z m' => m z (k m')) e

#print axioms over_one
#print axioms packet_bound
end
end SigmaCurve

/-! Use one integer parameter. Specializing the implicit polynomial family recovers the original equation in the other variable. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d B N p : ℕ} {f g : ℚ[X]}
open SigmaArc (Slots Vanish sample Patch Trace cover_count)
variable {α : Type} {P : Plane}
variable {T : Finset (ℕ × ℕ)}
open SigmaLinear (Family Param spec value slope Simple residue Batch)
variable {Q : Family 1}

def par {R : Type} (x : R) : Fin 1 → R := fun _ => x

def single : ℤ[X] →+* Param 1 :=
  eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

lemma specialize_single (x : ℤ) :
    (MvPolynomial.eval (par x)).comp single = evalRingHom x := by
  ext
  · simp [single]
  · simp [single,par]

lemma specialize_plane (P : Plane) (x : ℕ) :
    spec (P.map single) (par (x:ℤ)) = fiber P x := by
  rw [spec,Polynomial.map_map,specialize_single]
  rfl

lemma equations (P : Plane) : ∃ A : Finset (Family 1), ∀ x y : ℕ, Missing P x y →
    ∃ Q ∈ A, Simple Q (par (x:ℤ)) y := by
  obtain ⟨A,w⟩ := SigmaLinear.derivatives (P.map single)
  refine ⟨A,fun x y b => w _ _ ?_ ?_⟩
  · rw [specialize_plane]
    exact b.proper
  rw [value,specialize_plane]
  exact b.point

structure Regular (Q : Family 1) (p : ℕ) (z : ℕ × ℕ) : Prop where
  point : value Q (par (z.1:ℤ)) z.2=0
  simple : ¬(p:ℤ) ∣ slope Q (par (z.1:ℤ)) z.2

lemma Regular.modular {z : ℕ × ℕ} {r s : ZMod p} (h : Regular Q p z)
    (a : (z.1:ZMod p)=r) (b : (z.2:ZMod p)=s) :
    (residue Q (par r)).eval s=0 ∧ (residue Q (par r)).derivative.eval s≠0 := by
  have l : ∀ i, (par (z.1:ℤ) i:ZMod p)=par r i := by
    intro i
    simpa [par] using a
  obtain ⟨u,v⟩ := SigmaLinear.reduce_pair (w:=par (z.1:ℤ)) Q l (show ((z.2:ℤ):ZMod p)=s by simpa using b)
  rw [←u,h.point,Int.cast_zero,←v]
  exact ⟨rfl,mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.simple⟩

lemma Regular.member [Fact p.Prime] {z : ℕ × ℕ} {r : ZMod p} (h : Regular Q p z)
    (a : (z.1:ZMod p)=r) : (z.2:ZMod p) ∈ (residue Q (par r)).roots.toFinset := by
  obtain ⟨e,b⟩ := h.modular a rfl
  have t : residue Q (par r) ≠ 0 := by
    intro g
    rw [g,map_zero,eval_zero] at b
    exact b rfl
  exact Multiset.mem_toFinset.mpr ((mem_roots t).mpr e)

#print axioms specialize_single
#print axioms specialize_plane
#print axioms equations
#print axioms Regular.modular
#print axioms Regular.member
end
end SigmaCurve

/-! At one prime with two fixed residues the second coordinate has a polynomial lift in the first. Apply the two-column determinant at width forty. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d B N p : ℕ} {f g : ℚ[X]}
open SigmaArc (Slots Vanish sample Patch Trace cover_count)
variable {α : Type} {P : Plane}
variable {T : Finset (ℕ × ℕ)}
open SigmaLinear (Family Param spec value slope Simple residue Batch)
variable {Q : Family 1}

structure Admissible (P : Plane) (B : ℕ) (z : ℕ × ℕ) : Prop where
  lost : Missing P z.1 z.2
  small : z.1 ≤ B^42
  large : z.2 ≤ B^75

structure Level (B : ℕ) : Prop where
  large : 2 ≤ B
  fact : Nat.factorial 120 < B

lemma one_residue [Fact p.Prime] (r : Level B) (l : B^22 ≤ p)
    (v : ∀ z∈T, Admissible P B z) (h : ∀ z∈T, Regular Q p z)
    (a b : ZMod p) (e : ∀ z∈T, (z.1:ZMod p)=a) (f : ∀ z∈T, (z.2:ZMod p)=b) :
    T.card ≤ packetPrice P := by
  rcases T.eq_empty_or_nonempty with g|⟨x,w⟩
  · simp [g]
  let t (z : T) : ℤ := z.val.1
  let u (z : T) : ℤ := z.val.2
  have d := ((h x w).modular (e _ w) (f _ w)).2
  have a' (z : T) : (t z:ZMod p)=a := by simpa [t] using e _ z.property
  have b' (z : T) : (u z:ZMod p)=b := by simpa [u] using f _ z.property
  have s : Patch B p t := by
    refine ⟨r.large,r.fact,l,t ⟨x,w⟩,fun j => ?_⟩
    exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp
      ((a' ⟨x,w⟩).trans (a' j).symm))
  have m : Trace p t u := SigmaArc.implicit_trace (W:=fun j => par (t j))
    Q (fun _ => Trace.param p t) (par a) b (fun z _ => a' z) b'
    (fun z => (h _ z.property).point) d
  apply packet_bound (fun z g => (v z g).lost)
  apply s.small (Trace.param p t) m
  · intro z
    simpa only [t,Nat.abs_cast] using (show (z.val.1:ℤ) ≤ (B:ℤ)^42 from by
      exact_mod_cast (v _ z.property).small)
  intro z
  simpa only [u,Nat.abs_cast] using (show (z.val.2:ℤ) ≤ (B:ℤ)^75 from by
    exact_mod_cast (v _ z.property).large)

#print axioms one_residue
end
end SigmaCurve

/-! For each parameter residue, the number of simple root residues is bounded by the degree. Then sum over parameters, equations and candidate primes. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d B N p : ℕ} {f g : ℚ[X]}
open SigmaArc (Slots Vanish sample Patch Trace cover_count)
variable {α : Type} {P : Plane}
variable {T : Finset (ℕ × ℕ)}
open SigmaLinear (Family Param spec value slope Simple residue Batch)
variable {Q : Family 1}

lemma per_residue [Fact p.Prime] (r : Level B) (l : B^22 ≤ p)
    (v : ∀ z∈T, Admissible P B z) (h : ∀ z∈T, Regular Q p z)
    (a : ZMod p) (e : ∀ z∈T, (z.1:ZMod p)=a) :
    T.card ≤ Q.natDegree * packetPrice P := by
  let R := (residue Q (par a)).roots.toFinset
  have b : R.card ≤ Q.natDegree := (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans natDegree_map_le)
  refine le_trans (cover_count T R (fun z t => (z.2:ZMod p)=t)
    (packetPrice P) ?_ ?_) (Nat.mul_le_mul_right _ b)
  · exact fun z j => ⟨_,(h z j).member (e z j),rfl⟩
  exact fun b _ _ i => one_residue r l (fun z j => v z (i j)) (fun z j => h z (i j))
    a b (fun z j => e z (i j))

lemma per_prime [Fact p.Prime] (r : Level B) (l : B^22 ≤ p)
    (v : ∀ z∈T, Admissible P B z) (h : ∀ z∈T, Regular Q p z) :
    T.card ≤ p*(Q.natDegree*packetPrice P) := by
  have b : (univ : Finset (ZMod p)).card=p := by rw [card_univ,ZMod.card]
  refine le_trans (cover_count T univ (fun z a => (z.1:ZMod p)=a)
    (Q.natDegree*packetPrice P) (fun _ _ => ⟨_,mem_univ _,rfl⟩) ?_) (by rw [b])
  exact fun a _ _ i => per_residue r l (fun z j => v z (i j)) (fun z j => h z (i j)) a

def price (P : Plane) (A : Finset (Family 1)) (d : ℕ) :=
  d*A.card*2^d*(A.sup natDegree)*packetPrice P

lemma total {A : Finset (Family 1)} {J : Finset ℕ}
    (r : Level B) (g : Batch J (B^22) d) (v : ∀ z∈T, Admissible P B z)
    (h : ∀ z∈T, ∃ p∈J, ∃ Q∈A, Regular Q p z) :
    T.card ≤ price P A d * B^22 := by
  let m := A.card*((2^d*B^22)*(A.sup natDegree*packetPrice P))
  have t : J.card*m=price P A d*B^22 := by
    rw [g.1]
    unfold m price
    ring
  refine le_trans (cover_count T J (fun z p => ∃ Q∈A,Regular Q p z)
    m h ?_) t.le
  intro p a Z o f
  obtain ⟨b,w,e⟩ := g.2 p a
  have : Fact p.Prime := ⟨b⟩
  refine cover_count Z A (fun z Q => Regular Q p z) _ f ?_
  intro Q j Y u l
  exact (per_prime r w.le (fun z k => v z (o (u k))) l).trans
    (Nat.mul_le_mul e (Nat.mul_le_mul_right _ (le_sup (f:=natDegree) j)))

#print axioms per_residue
#print axioms per_prime
#print axioms total
end
end SigmaCurve

/-! A fixed number of primes suffices to preserve one simple equation at each point. This bounds all exceptional points in the rectangle. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d B N p : ℕ} {f g : ℚ[X]}
open SigmaArc (Slots Vanish sample Patch Trace cover_count)
variable {α : Type} {P : Plane}
variable {T : Finset (ℕ × ℕ)}
open SigmaLinear (Family Param spec value slope Simple residue Batch)
variable {Q : Family 1}

lemma avoid {A : Finset (Family 1)} (r : Level B)
    (a : ∀ Q∈A, ∀ z : ℕ × ℕ, Admissible P B z →
        (slope Q (par (z.1:ℤ)) z.2).natAbs ≤ B^d)
    {J : Finset ℕ} (g : Batch J (B^22) (d+1))
    {z : ℕ × ℕ} (v : Admissible P B z) (l : Q∈A)
    (s : Simple Q (par (z.1:ℤ)) z.2) : ∃ p∈J, Regular Q p z := by
  obtain ⟨p,m,e⟩ := SigmaLinear.avoid g (Nat.one_lt_pow (by decide) r.large)
    (Int.natAbs_pos.mpr s.2)
    ((a Q l z v).trans (Nat.pow_le_pow_left (Nat.le_self_pow (by decide) _) d))
  exact ⟨p,m,s.1,fun h => e (by simpa using Int.natAbs_dvd_natAbs.mpr h)⟩

lemma prices (P : Plane) :
    ∃ D : ℕ, ∀ B : ℕ, Level B → ∀ T : Finset (ℕ × ℕ),
      (∀ z∈T, Admissible P B z) → T.card ≤ D*B^22 := by
  obtain ⟨A,e⟩ := equations P
  obtain ⟨k,g⟩ := SigmaLinear.slope_cost A
  refine ⟨price P A (75*k+1),?_⟩
  intro B r T b
  obtain ⟨J,v⟩ := SigmaLinear.batch (75*k+1) (show 0 < B^22 by have := r.large;positivity)
  have c : ∀ Q∈A, ∀ z : ℕ × ℕ, Admissible P B z →
      (slope Q (par (z.1:ℤ)) z.2).natAbs ≤ B^(75*k) := by
    intro Q u z h
    rw [pow_mul]
    apply g u (Nat.one_lt_pow (by decide) r.large)
    · intro i
      simp only [par,Nat.abs_cast]
      exact_mod_cast h.small.trans (Nat.pow_le_pow_right (by have := r.large;omega) (by decide : 42 ≤ 75))
    simp only [Nat.abs_cast]
    exact_mod_cast h.large
  refine total r v b (A:=A) ?_
  intro z m
  obtain ⟨Q,u,h⟩ := e _ _ (b z m).lost
  obtain ⟨p,w,y⟩ := avoid r c v (b z m) u h
  exact ⟨p,w,Q,u,y⟩

#print axioms avoid
#print axioms prices
end
end SigmaCurve

/-! All integer points in the rectangle over sufficiently large first coordinates lie on fixed polynomial graphs, apart from a short list. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d B N p : ℕ} {f g : ℚ[X]}
open SigmaArc (Slots Vanish sample Patch Trace cover_count)
variable {α : Type} {P : Plane}
variable {T : Finset (ℕ × ℕ)}
open SigmaLinear (Family Param spec value slope Simple residue Batch)
variable {Q : Family 1}

def covers (P : Plane) (B : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  ∀ x y : ℕ, B ≤ x → x ≤ B^42 → y ≤ B^75 → zeroAt P x y →
    Link (charts P) x y ∨ (x,y) ∈ T

theorem cover (h : P≠0) :
    ∃ D : ℕ, ∀ᶠ B : ℕ in atTop, ∃ T : Finset (ℕ × ℕ), T.card ≤ D*B^22 ∧ covers P B T := by
  obtain ⟨D,r⟩ := prices P
  obtain ⟨M,k⟩ := eventually_atTop.1 (missing h)
  refine ⟨D,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 2,
    eventually_gt_atTop (Nat.factorial 120)] with B b e f
  let S := range (B^42+1) ×ˢ range (B^75+1)
  let T := S.filter (Admissible P B)
  refine ⟨T,r B ⟨e,f⟩ T (fun z a => (mem_filter.mp a).2),?_⟩
  intro x y m u v w
  by_cases a : Link (charts P) x y
  · exact Or.inl a
  exact Or.inr (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le u),mem_range.mpr (Nat.lt_succ_of_le v)⟩,
    k x (b.trans m) y w a,u,v⟩)

def atlas (F : Finset Plane) := F.biUnion charts

lemma link_mono {E L : Finset ℚ[X]} (h : E ⊆ L) (l : Link E x y) : Link L x y := by
  obtain ⟨f,a,b⟩ := l
  exact ⟨f,h a,b⟩

theorem covers_all (F : Finset Plane) :
    ∃ D : ℕ, ∀ᶠ B : ℕ in atTop, ∃ T : Finset (ℕ × ℕ), T.card ≤ D*B^22 ∧
      ∀ P∈F, P≠0 → ∀ x y : ℕ, B ≤ x → x ≤ B^42 → y ≤ B^75 → zeroAt P x y →
        Link (atlas F) x y ∨ (x,y) ∈ T := by
  have p (P : Plane) : ∃ D : ℕ, ∀ᶠ B : ℕ in atTop, ∃ T : Finset (ℕ × ℕ),
      T.card ≤ D*B^22 ∧ (P≠0 → covers P B T) := by
    by_cases h : P=0
    · exact ⟨0,Eventually.of_forall fun B => ⟨∅,by simp,fun g => (g h).elim⟩⟩
    obtain ⟨C,r⟩ := cover h
    refine ⟨C,r.mono fun B e => ?_⟩
    obtain ⟨T,b,z⟩ := e
    exact ⟨T,b,fun _ => z⟩
  choose D r using p
  have l : ∀ᶠ B : ℕ in atTop, ∀ P : F, ∃ T : Finset (ℕ × ℕ),
      T.card ≤ D P*B^22 ∧ (P.val≠0 → covers P B T) :=
    eventually_all.mpr fun P => r P
  refine ⟨F.card*F.sup D,?_⟩
  filter_upwards [l] with B w
  choose T u v using w
  let A := (univ : Finset F).biUnion T
  have e : A.card ≤ F.card*(F.sup D*B^22) := by
    simpa only [card_univ,Fintype.card_coe] using
      card_biUnion_le_card_mul (univ : Finset F) T (F.sup D*B^22)
        (fun i _ => (u i).trans (Nat.mul_le_mul_right _ (le_sup (f:=D) i.property)))
  refine ⟨A,by rwa [mul_assoc],?_⟩
  intro P a h x y b t q z
  rcases v ⟨P,a⟩ h x y b t q z with m|m
  · exact Or.inl (link_mono (fun f k => mem_biUnion.mpr ⟨P,a,k⟩) m)
  exact Or.inr (mem_biUnion.mpr ⟨⟨P,a⟩,mem_univ _,m⟩)

#print axioms cover
#print axioms link_mono
#print axioms covers_all
end
end SigmaCurve

/-! An equality between univariate rational polynomials yields a fixed integral plane equation, nonzero if the second polynomial is nonconstant. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d B N p : ℕ} {f g : ℚ[X]}
open SigmaArc (Slots Vanish sample Patch Trace cover_count)
variable {α : Type} {P : Plane}
variable {T : Finset (ℕ × ℕ)}
open SigmaLinear (Family Param spec value slope Simple residue Batch)
variable {Q : Family 1}

def difference (F G : ℤ[X]) : Plane := G.map C - C F

lemma difference_at (F G : ℤ[X]) (x : ℕ) :
    fiber (difference F G) x=G-C (F.eval (x:ℤ)) := by
  have z : (evalRingHom (x:ℤ)).comp C = RingHom.id ℤ := by
    ext
    exact eval_C
  rw [fiber,difference,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_map,z,Polynomial.map_id]
  rfl

lemma difference_ne {F G : ℤ[X]} (h : 0 < G.natDegree) : difference F G ≠ 0 := by
  intro e
  have m := difference_at F G 0
  rw [e,fiber,Polynomial.map_zero] at m
  have q := sub_eq_zero.mp m.symm
  exact h.ne' (by rw [q,natDegree_C])

lemma plane_for (f g : ℚ[X]) :
    ∃ P : Plane, (0 < g.natDegree → P≠0) ∧
      ∀ x y : ℕ, f.eval (x:ℚ)=g.eval (y:ℚ) → zeroAt P x y := by
  obtain ⟨a,p,F,h⟩ := clear f
  obtain ⟨b,q,G,k⟩ := clear g
  have A : (a:ℚ) ≠ 0 := by positivity
  have B : (b:ℚ) ≠ 0 := by positivity
  have t : upZ (C (a:ℤ)*G)=C (a:ℚ)*(C (b:ℚ)*g) := by
    rw [map_mul,k]
    simp [upZ]
  have u : upZ (C (b:ℤ)*F)=C (b:ℚ)*(C (a:ℚ)*f) := by
    rw [map_mul,h]
    simp [upZ]
  refine ⟨difference (C (b:ℤ)*F) (C (a:ℤ)*G),fun l => difference_ne ?_,?_⟩
  · have w : (upZ (C (a:ℤ)*G)).natDegree ≤ (C (a:ℤ)*G).natDegree := natDegree_map_le
    rw [t,natDegree_C_mul A,natDegree_C_mul B] at w
    exact l.trans_le w
  intro x y h
  change (fiber _ x).eval (y:ℤ)=0
  rw [difference_at,eval_sub,eval_C,sub_eq_zero]
  apply (Int.cast_injective (α:=ℚ))
  rw [←up_eval,←up_eval,u,t,eval_C_mul,eval_C_mul,eval_C_mul,eval_C_mul,
    Int.cast_natCast,Int.cast_natCast,h]
  ring

#print axioms difference_at
#print axioms difference_ne
#print axioms plane_for
end
end SigmaCurve

/-! For two consecutive charted rows their smaller primes satisfy one of a fixed finite list of plane equations. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d B N p : ℕ} {f g : ℚ[X]}
open SigmaArc (Slots Vanish sample Patch Trace cover_count)
variable {α : Type} {P : Plane}
variable {T : Finset (ℕ × ℕ)}
open SigmaLinear (Family Param spec value slope Simple residue Batch)
variable {Q : Family 1}
variable {q a v b : ℕ} {V : Finset Frame} {F : Finset Plane}

def edge (x y : Frame) := (plane_for (Frame.next x) (Frame.head y)).choose
def transitions (V : Finset Frame) :=
  (V ×ˢ V).image (fun r => edge r.1 r.2)

lemma head_pos {C : Frame} {t : ℚ} (h : C.1=X ∨ C.2=X)
    (v : At C t q a) (p : 0 < q) (r : 0 < a) :
    0 < (Frame.head C).natDegree := by
  have x : C.1≠0 := by
    intro e
    have s := v.1
    rw [e,eval_zero] at s
    exact (by positivity : (q:ℚ)≠0) s.symm
  have y : C.2≠0 := by
    intro e
    have s := v.2
    rw [e,eval_zero] at s
    exact (by positivity : (a:ℚ)≠0) s.symm
  rw [Frame.head,natDegree_mul y (pow_ne_zero 2 x),natDegree_pow]
  rcases h with l|l <;> rw [l,natDegree_X] <;> omega

lemma chart_edge (h : Chart V q a) (s : Chart V v b) (p : 0 < v) (r : 0 < b)
    (l : b*v^2+1=(a+1)*(q^2+q+1)) :
    ∃ P∈transitions V, P≠0 ∧ zeroAt P (min q a) (min v b) := by
  obtain ⟨C,c,_,e⟩ := h
  obtain ⟨D,d,f,g⟩ := s
  have z := (plane_for (Frame.next C) (Frame.head D)).choose_spec
  refine ⟨edge C D,mem_image.mpr ⟨(C,D),mem_product.mpr ⟨c,d⟩,rfl⟩,
    z.1 (head_pos f g p r),z.2 _ _ ?_⟩
  rw [Nat.cast_min,Nat.cast_min,e.next,g.head,sub_eq_iff_eq_add]
  exact_mod_cast l.symm

def frames (F : Finset Plane) : Finset Frame :=
  ((atlas F).image (fun f => (X,f))) ∪ ((atlas F).image (fun f => (f,X)))

lemma chart (p : Link (atlas F) (min q a) (max q a)) : Chart (frames F) q a := by
  obtain ⟨f,h,v⟩ := p
  rw [Nat.cast_min,Nat.cast_max] at v
  rcases le_total q a with b|b
  · have z : (q:ℚ) ≤ a := by exact_mod_cast b
    rw [min_eq_left z,max_eq_right z] at v
    refine ⟨(X,f),mem_union_left _ (mem_image_of_mem _ h),Or.inl rfl,?_⟩
    rw [min_eq_left z]
    exact ⟨eval_X,v⟩
  have z : (a:ℚ) ≤ q := by exact_mod_cast b
  rw [min_eq_right z,max_eq_left z] at v
  refine ⟨(f,X),mem_union_right _ (mem_image_of_mem _ h),Or.inr rfl,?_⟩
  rw [min_eq_right z]
  exact ⟨v,eval_X⟩

#print axioms head_pos
#print axioms chart_edge
#print axioms chart
end
end SigmaCurve

/-! Read a row from its frame and input. Each row belongs to at most one transition to another prime pair. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d B N p : ℕ} {f g : ℚ[X]}
open SigmaArc (Slots Vanish sample Patch Trace cover_count)
variable {α : Type} {P : Plane}
variable {T : Finset (ℕ × ℕ)}
open SigmaLinear (Family Param spec value slope Simple residue Batch)
variable {Q : Family 1}
variable {q a v b : ℕ} {V : Finset Frame} {F : Finset Plane}

def marked (F : Finset Plane) (q a : ℕ) :=
  ∃ P∈F, P≠0 ∧ zeroAt P (min q a) (max q a)

def readPair (w : Frame × (ℕ × ℕ)) : ℕ × ℕ :=
  (((w.1.1.eval (w.2.1:ℚ)).num).toNat,((w.1.2.eval (w.2.1:ℚ)).num).toNat)

def inputs (V : Finset Frame) (U T : Finset (ℕ × ℕ)) :=
  U ∪ U.image Prod.swap ∪ (V ×ˢ T).image readPair

lemma from_pair {U : Finset (ℕ × ℕ)} (h : (min q a,max q a) ∈ U) :
    (q,a) ∈ inputs V U T := by
  apply mem_union_left
  rcases le_total q a with l|l
  · rw [min_eq_left l,max_eq_right l] at h
    exact mem_union_left _ h
  rw [min_eq_right l,max_eq_left l] at h
  exact mem_union_right _ (mem_image.mpr ⟨(a,q),h,rfl⟩)

lemma from_chart {U : Finset (ℕ × ℕ)} (h : Chart V q a) (t : (min q a,x)∈T) :
    (q,a)∈inputs V U T := by
  obtain ⟨f,e,_,s,r⟩ := h
  apply mem_union_right
  refine mem_image.mpr ⟨(f,min q a,x),mem_product.mpr ⟨e,t⟩,?_⟩
  simp [readPair,Nat.cast_min,s,r]

lemma input_count (V : Finset Frame) (U T : Finset (ℕ × ℕ)) :
    (inputs V U T).card ≤ U.card+U.card+V.card*T.card := by
  unfold inputs
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)) ?_
  exact card_image_le.trans (by rw [card_product])

def Next (q a : ℕ) (z : ℕ × ℕ) : Prop :=
  z.1.Prime ∧ z.2.Prime ∧ z.2*z.1^2+1=(a+1)*(q^2+q+1)

def delta (z : ℕ × ℕ) : ℤ × ℤ :=
  if h : ∃ y, Next z.1 z.2 y then ((h.choose.1:ℤ)-z.1,(h.choose.2:ℤ)-z.2) else (0,0)

lemma delta_eq (p : v.Prime) (r : b.Prime) (t : b*v^2+1=(a+1)*(q^2+q+1)) :
    delta (q,a)=((v:ℤ)-q,(b:ℤ)-a) := by
  unfold delta
  split
  · rename_i h
    obtain ⟨l,m⟩ := forced p r h.choose_spec.1.one_lt h.choose_spec.2.1.one_lt
      (Nat.add_right_cancel (h.choose_spec.2.2.trans t.symm))
    rw [l,m]
  · rename_i h
    exact (h ⟨(v,b),p,r,t⟩).elim

#print axioms from_pair
#print axioms from_chart
#print axioms input_count
#print axioms delta_eq
end
end SigmaCurve

/-! Every row in the quintic box puts its smaller prime within the first coordinate bound and both primes within the second. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {x y n m d B N p : ℕ} {f g : ℚ[X]}
open SigmaArc (Slots Vanish sample Patch Trace cover_count)
variable {α : Type} {P : Plane}
variable {T : Finset (ℕ × ℕ)}
open SigmaLinear (Family Param spec value slope Simple residue Batch)
variable {Q : Family 1}
variable {q a v b : ℕ} {V : Finset Frame} {F : Finset Plane}

structure Fits (B q a : ℕ) : Prop where
  lo : B ≤ min q a
  small : min q a ≤ B^42
  large : max q a ≤ B^75

lemma fits (e : 0 < B) (l : B ≤ N) (v : N ≤ B^25)
    (p : N < q) (r : N < a) (u : a*q^2 ≤ N^5) : Fits B q a := by
  refine ⟨le_min (by omega) (by omega),?_,?_⟩
  · by_contra! b
    have k : (B^25)^5 ≤ B^42*(B^42)^2 := by
      rw [←pow_mul,←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right e (by decide)
    have m := Nat.mul_lt_mul_of_lt_of_le (lt_min_iff.mp b).2
      (Nat.pow_le_pow_left (lt_min_iff.mp b).1.le 2) (pow_pos (by omega : 0 < q) 2)
    exact m.not_ge (u.trans ((Nat.pow_le_pow_left v 5).trans k))
  have w : max q a ≤ N^3 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < N) 2)
    rw [←pow_add]
    apply le_trans _ u
    rcases le_total q a with h|h
    · rw [max_eq_right h,mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p.le 2)
    rw [max_eq_left h,pow_two,pow_two,←mul_assoc a]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul r.le p.le)
  exact w.trans ((Nat.pow_le_pow_left v 3).trans (pow_mul B 25 3).symm.le)

def Provides (F : Finset Plane) (B : ℕ) (T : Finset (ℕ × ℕ)) :=
  ∀ P∈F, P≠0 → ∀ x y : ℕ, B ≤ x → x ≤ B^42 → y ≤ B^75 → zeroAt P x y →
    Link (atlas F) x y ∨ (x,y) ∈ T

lemma site {U : Finset (ℕ × ℕ)} (l : Provides F B U) (m : marked F q a)
    (w : Fits B q a) (n : (q,a)∉inputs V U T) : Chart (frames F) q a := by
  obtain ⟨P,p,e,b⟩ := m
  exact chart ((l P p e _ _ w.lo w.small w.large b).resolve_right
    fun h => n (from_pair h))

lemma edge_site {U : Finset (ℕ × ℕ)} (r : Provides (transitions V) B T)
    (x : Chart V q a) (y : Chart V v b) (p : 0 < v) (e : 0 < b)
    (g : b*v^2+1=(a+1)*(q^2+q+1)) (w : Fits B q a) (h : Fits B v b)
    (n : (q,a)∉inputs V U T) :
    Link (atlas (transitions V)) (min q a) (min v b) := by
  obtain ⟨P,c,f,t⟩ := chart_edge x y p e g
  exact (r P c f _ _ w.lo w.small ((min_le_max : min v b ≤ max v b).trans h.large) t).resolve_right
    fun a => n (from_chart x a)

#print axioms fits
#print axioms site
#print axioms edge_site
end
end SigmaCurve

/-! A window avoiding the exceptional inputs would give a track ruled out by the prime progression argument. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {q a : ℕ → ℕ} {B k N D x y i j : ℕ} {T U : Finset (ℕ × ℕ)}
variable {V : Finset Frame} {F : Finset Plane}

structure Window (F : Finset Plane) (N k : ℕ) (q a : ℕ → ℕ) : Prop where
  pair : ∀ i ≤ k, (q i).Prime ∧ (a i).Prime ∧ N < q i ∧ N < a i ∧ a i*q i^2 ≤ N^5
  step : ∀ i < k, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)
  on : ∀ i ≤ k, marked F (q i) (a i)

def Sites (F : Finset Plane) (N k : ℕ) (I : Finset (ℕ × ℕ)) :=
  ∀ q a : ℕ → ℕ, Window F N k q a → ∃ i ≤ k, (q i,a i)∈I

lemma to_track (w : Window F N k q a) (b : 0 < B) (l : B ≤ N) (v : N ≤ B^25)
    (d : k ≤ N) (p : Provides F B U) (r : Provides (transitions (frames F)) B T)
    (h : ∀ i ≤ k, (q i,a i)∉inputs (frames F) U T) :
    Track (frames F) (atlas (transitions (frames F))) k k q a := by
  have m (i : ℕ) (j : i ≤ k) : Fits B (q i) (a i) := by
    obtain ⟨_,_,x,y,z⟩ := w.pair i j
    exact fits b l v x y z
  have u (i : ℕ) (j : i ≤ k) := site p (w.on i j) (m i j) (h i j)
  constructor
  · intro i j
    obtain ⟨x,y,z,t,_⟩ := w.pair i j
    exact ⟨x,y,d.trans_lt z,d.trans_lt t,u i j⟩
  intro i j
  have s := w.pair (i+1) j
  exact ⟨w.step i j,edge_site r (u i j.le) (u (i+1) j) s.1.pos s.2.1.pos
    (w.step i j) (m i j.le) (m (i+1) j) (h i j.le)⟩

theorem scaled (F : Finset Plane) :
    ∃ k D : ℕ, 0 < k ∧ ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, B ≤ N → N ≤ B^25 →
      ∃ I : Finset (ℕ × ℕ), I.card ≤ D*B^22 ∧ Sites F N k I := by
  obtain ⟨k,b,h⟩ := bounded (frames F) (atlas (transitions (frames F)))
  obtain ⟨A,p⟩ := covers_all F
  obtain ⟨C,r⟩ := covers_all (transitions (frames F))
  refine ⟨k,A+A+(frames F).card*C,b,?_⟩
  filter_upwards [p,r,eventually_ge_atTop k] with B u t l
  obtain ⟨U,m,v⟩ := u
  obtain ⟨T,n,j⟩ := t
  intro N x y
  refine ⟨inputs (frames F) U T,(input_count _ _ _).trans ?_,?_⟩
  · rw [add_mul,add_mul,mul_assoc]
    exact Nat.add_le_add (Nat.add_le_add m m) (Nat.mul_le_mul_left _ n)
  intro q a w
  by_contra! e
  exact h q a (to_track w (b.trans_le l) x y (l.trans x) v j e)

#print axioms to_track
#print axioms scaled
end
end SigmaCurve

/-! For fixed plane equations one list of prime pairs meets every marked window. The constant in the count and the window length depend only on the equations. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {q a : ℕ → ℕ} {B k N D x y i j : ℕ} {T U : Finset (ℕ × ℕ)}
variable {V : Finset Frame} {F : Finset Plane}

lemma choose_scale (b : 2^24≤ B) (l : B=Nat.nthRoot 24 N) :
    B^24≤ N ∧ N≤ B^25 := by
  have u : 1≤ B := (by decide : 1≤2^24).trans b
  constructor
  · rw [l]
    exact Nat.pow_nthRoot_le (.inl (by decide))
  have z : ¬(B+1)^24≤ N := mt (Nat.le_nthRoot_iff (by decide : 24≠0)).mpr (by rw [←l];omega)
  refine (lt_of_not_ge z).le.trans ((Nat.pow_le_pow_left (show B+1≤2*B by omega) 24).trans ?_)
  rw [mul_pow,pow_succ' B 24]
  exact Nat.mul_le_mul_right _ b


lemma power_bound (d : T.card ≤ D*B^22) (l : B^24 ≤ N) :
    T.card^12 ≤ D^12*N^11 := by
  refine (Nat.pow_le_pow_left d 12).trans ?_
  rw [mul_pow,←pow_mul,show 22*12=24*11 by decide,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 11)

theorem curve_sites (F : Finset Plane) :
    ∃ k C : ℕ, 0 < k ∧ ∀ᶠ N : ℕ in atTop, ∃ I : Finset (ℕ × ℕ),
      I.card^12 ≤ C*N^11 ∧ Sites F N k I := by
  obtain ⟨k,D,h,r⟩ := scaled F
  obtain ⟨M,v⟩ := eventually_atTop.mp r
  refine ⟨k,D^12,h,?_⟩
  filter_upwards [eventually_ge_atTop ((M+2^24)^24)] with N w
  let B := Nat.nthRoot 24 N
  have b : M+2^24 ≤ B := (Nat.le_nthRoot_iff (by decide : 24≠0)).mpr w
  obtain ⟨x,y⟩ := choose_scale (B:=B) (by omega) rfl
  obtain ⟨I,d,a⟩ := v B (by omega) N ((Nat.le_self_pow (by decide) _).trans x) y
  exact ⟨I,power_bound d x,a⟩

lemma save (a : x^12 ≤ D*N^11) (d : D^13 ≤ N) : x^13 ≤ N^12 := by
  apply le_of_pow_le_pow_left₀ (by decide : 12 ≠ 0) (Nat.zero_le _)
  rw [←pow_mul,mul_comm 13 12,pow_mul]
  refine (Nat.pow_le_pow_left a 13).trans ?_
  rw [mul_pow,←pow_mul,←pow_mul,show 12*12=11*13+1 by decide,pow_succ' N (11*13)]
  exact Nat.mul_le_mul_right _ d

theorem short_sites (F : Finset Plane) :
    ∃ k T : ℕ, 0 < k ∧ ∀ N ≥ T, ∃ I : Finset (ℕ × ℕ),
      I.card^13 ≤ N^12 ∧ Sites F N k I := by
  obtain ⟨k,C,b,h⟩ := curve_sites F
  obtain ⟨M,r⟩ := eventually_atTop.mp h
  refine ⟨k,M+C^13,b,fun N p => ?_⟩
  obtain ⟨I,c,t⟩ := r N (by omega)
  exact ⟨I,save c (by omega),t⟩

#print axioms choose_scale
#print axioms power_bound
#print axioms curve_sites
#print axioms save
#print axioms short_sites
end
end SigmaCurve

/-! Allow any fixed finite collection of integral plane curves in the actual ordered prime pair, with the curve and the order of the two primes varying along the chain. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {q a : ℕ → ℕ} {B k N D x y i j : ℕ} {T U : Finset (ℕ × ℕ)}
variable {V : Finset Frame} {F : Finset Plane}

def ordered (F : Finset Plane) := F ∪ F.image Bivariate.swap

lemma flipped {P : Plane} (m : P.evalEval (x:ℤ) (y:ℤ)=0) :
    zeroAt (Bivariate.swap P) y x := by
  unfold zeroAt
  rw [map_evalRingHom_eval]
  have h := Bivariate.aevalAeval_swap (y:ℤ) (x:ℤ) P
  rw [coe_aevalAeval_eq_evalEval,coe_aevalAeval_eq_evalEval] at h
  exact h.trans m

lemma order_mark {P : Plane} (p : P∈F) (g : P≠0)
    (m : P.evalEval (x:ℤ) (y:ℤ)=0) : marked (ordered F) x y := by
  rcases le_total x y with h|h
  · refine ⟨P,mem_union_left _ p,g,?_⟩
    rw [min_eq_left h,max_eq_right h,zeroAt,map_evalRingHom_eval]
    exact m
  refine ⟨_,mem_union_right _ (mem_image_of_mem Bivariate.swap p),?_,?_⟩
  · intro e
    exact g (Bivariate.swap.injective (e.trans (map_zero _).symm))
  rw [min_eq_right h,max_eq_left h]
  exact flipped m

def inside (F : Finset Plane) (k L : ℕ) (a q : ℕ → ℕ) :=
  ∃ j : ℕ, j+k < L ∧ ∀ i ≤ k, ∃ P∈F, P≠0 ∧ P.evalEval (q (j+i):ℤ) (a (j+i):ℤ)=0

lemma hit {L : ℕ} (h : Sites (ordered F) N k T)
    (p : ∀ i ≤ L, (q i).Prime ∧ (a i).Prime ∧ N < q i ∧ N < a i ∧ a i*q i^2 ≤ N^5)
    (r : ∀ i < L, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1))
    (w : inside F k L a q) :
    ∃ i < L, ((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i) ∈ T.image delta := by
  obtain ⟨j,b,m⟩ := w
  have z : Window (ordered F) N k (fun i => q (j+i)) (fun i => a (j+i)) := by
    refine ⟨fun i l => p _ (by omega),?_,?_⟩
    · intro i l
      exact r (j+i) (by omega)
    intro i l
    obtain ⟨P,v,e,s⟩ := m i l
    exact order_mark v e s
  obtain ⟨i,l,v⟩ := h _ _ z
  have t := p (j+i+1) (by omega)
  exact ⟨j+i,by omega,mem_image.mpr ⟨_,v,delta_eq t.1 t.2.1 (r _ (by omega))⟩⟩

#print axioms flipped
#print axioms order_mark
#print axioms hit
end
end SigmaCurve

/-! A sublinear list hits every sufficiently long segment lying in a fixed finite union of plane curves. No congruences on the primes are needed. -/

namespace SigmaCurve
noncomputable section
open Finset Polynomial Filter
open scoped Classical BigOperators

variable {q a : ℕ → ℕ} {B k N D x y i j : ℕ} {T U : Finset (ℕ × ℕ)}
variable {V : Finset Frame} {F : Finset Plane}

def Hits (F : Finset Plane) (k N : ℕ) (S : Finset (ℤ × ℤ)) :=
  ∀ L : ℕ, ∀ a q : ℕ → ℕ,
    (∀ i ≤ L, (q i).Prime ∧ (a i).Prime ∧ N < q i ∧ N < a i ∧ a i*q i^2 ≤ N^5) →
    (∀ i < L, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
    inside F k L a q →
    ∃ i < L, ((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i) ∈ S

theorem curve_hits (F : Finset Plane) :
    ∃ k C T : ℕ, 0 < k ∧ ∀ N ≥ T, ∃ S : Finset (ℤ × ℤ),
      S.card^12 ≤ C*N^11 ∧ S.card^13 ≤ N^12 ∧ Hits F k N S := by
  obtain ⟨k,C,b,h⟩ := curve_sites (ordered F)
  obtain ⟨M,r⟩ := eventually_atTop.mp h
  refine ⟨k,C,M+C^13,b,fun N p => ?_⟩
  obtain ⟨I,c,t⟩ := r N (by omega)
  have d := (Nat.pow_le_pow_left (show (I.image delta).card ≤ I.card from card_image_le) 12).trans c
  exact ⟨I.image delta,d,save d (by omega),fun _ _ _ => hit t⟩

theorem fixed_curve (P : Polynomial (ℤ[X])) (h : P≠0) :
    ∃ k T : ℕ, 0 < k ∧ ∀ N ≥ T, ∃ S : Finset (ℤ × ℤ), S.card^13 ≤ N^12 ∧
      ∀ L : ℕ, ∀ a q : ℕ → ℕ,
      (∀ i ≤ L, (q i).Prime ∧ (a i).Prime ∧ N < q i ∧ N < a i ∧ a i*q i^2 ≤ N^5) →
      (∀ i < L, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
      (∃ j : ℕ, j+k < L ∧ ∀ i ≤ k, P.evalEval (q (j+i):ℤ) (a (j+i):ℤ)=0) →
      ∃ i < L, ((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i) ∈ S := by
  obtain ⟨k,_,T,l,r⟩ := curve_hits {P}
  refine ⟨k,T,l,fun N b => ?_⟩
  obtain ⟨S,_,e,g⟩ := r N b
  refine ⟨S,e,?_⟩
  rintro L a q v w ⟨j,d,p⟩
  exact g L a q v w ⟨j,d,fun i t => ⟨P,mem_singleton_self _,h,p i t⟩⟩

#print axioms curve_hits
#print axioms fixed_curve
end
end SigmaCurve
