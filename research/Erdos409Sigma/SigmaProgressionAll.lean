import SigmaUltralogAll
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
import Mathlib
import SigmaThreeMinAll

/-! Reduced heights of rational ratios and a way to pay once for a large square divisor. -/

namespace SigmaProgression
noncomputable section
open Finset
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry ArithmeticJacobian
open OAI.NumberTheory.Vojta.Unbounded LinearForms
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaUltralog
open Real (log)

variable {x y u k s n m d H L N A B : ℕ} {I : Type} [Fintype I]

lemma fraction (hx : 0 < x) (h : x ≤ y) :
    ∃ a : ℕ, 0 < a ∧ a ≤ y ∧ y ∣ x*a ∧ height ((y:ℚ)/x)=log (a:ℝ) := by
  let g := y.gcd x
  let a := y/g
  let b := x/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left x (hx.trans_le h)
  have ha : a*g=y := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hb : b*g=x := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hp : 0 < b := Nat.pos_of_mul_pos_right (hb.symm ▸ hx : 0 < b*g)
  have hab : b ≤ a := Nat.div_le_div_right h
  have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have e : (y:ℚ)/x=(a:ℚ)/b := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    exact_mod_cast show y*b=a*x by rw [←ha,←hb]; ring
  have p : (0:ℤ) < b := by exact_mod_cast hp
  have c : (a:ℤ).natAbs.Coprime (b:ℤ).natAbs := hc
  have hn := Rat.num_div_eq_of_coprime p c
  have hd := Rat.den_div_eq_of_coprime p c
  push_cast at hn hd
  refine ⟨a,hp.trans_le hab,Nat.div_le_self ..,⟨b,?_⟩,?_⟩
  · rw [←ha,←hb]; ring
  rw [e,height_eq,Rat.logHeight₁_eq_log_max,hn,Int.natAbs_natCast,Int.ofNat_inj.mp hd,
    max_eq_left hab,Module.finrank_self,Nat.cast_one,div_one]

lemma pay (hx : 0 < x) (hk : 0 < k) (ks : B*k ≤ s) (strict : k < s)
    (hy : y=x+u*k) (p : s.Prime) (cop : s.Coprime u) (sq : s^2 ∣ y) :
    ∃ a w : ℕ, 0 < a ∧ a ≤ y ∧ 0 < w ∧ k ∣ w ∧ B*w ≤ a ∧
      y ∣ x*w^2 ∧ height ((y:ℚ)/x)=log (a:ℝ) := by
  have sc : s.Coprime x := by
    rw [p.coprime_iff_not_dvd]
    intro d
    have ds := (dvd_pow_self s (by decide : 2 ≠ 0)).trans sq
    rw [hy,Nat.dvd_add_right d] at ds
    exact strict.not_ge (Nat.le_of_dvd hk (cop.dvd_of_dvd_mul_left ds))
  obtain ⟨a,pa,ay,d,h⟩ := fraction hx (show x ≤ y by omega)
  obtain ⟨j,rfl⟩ := (sc.pow_left 2).dvd_of_dvd_mul_left (sq.trans d)
  have pj : 0 < j := Nat.pos_of_mul_pos_left pa
  refine ⟨s^2*j,k*(s*j),pa,ay,Nat.mul_pos hk (Nat.mul_pos p.pos pj),dvd_mul_right ..,?_,?_,h⟩
  · rw [←mul_assoc]
    exact (Nat.mul_le_mul_right (s*j) ks).trans_eq (by ring)
  apply d.trans
  exact Nat.mul_dvd_mul_left _ ⟨k^2*j,by ring⟩

#print axioms fraction
#print axioms pay
end
end SigmaProgression

/-! Controlling all numerator, denominator and difference primes for a tuple of ratios. -/

namespace SigmaProgression
noncomputable section
open Finset
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry ArithmeticJacobian
open OAI.NumberTheory.Vojta.Unbounded LinearForms
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaUltralog
open Real (log)

variable {x y u k s n m d H L N A B : ℕ} {I : Type} [Fintype I]

lemma units {D w : ℕ} (v : FinPlace ℚ) (h : v.abv (D:ℚ)=1)
    (hx : 0 < x) (hxd : x ∣ D) (hud : u ∣ D) (hwd : w ∣ D)
    (hy : y=x+u*k) (hk : k ∣ w) (hd : y ∣ x*w^2) :
    v.abv ((y:ℚ)/x)=1 ∧ v.abv (1-(y:ℚ)/x)=1 := by
  have cx := unit_dvd v hxd h
  have cu := unit_dvd v hud h
  have cw := unit_dvd v hwd h
  have ck := unit_dvd v hk cw
  have cy := unit_dvd v hd (by rw [Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,cx,cw,one_pow,one_mul])
  have e : 1-(y:ℚ)/x= -((u:ℚ)*k/x) := by
    rw [hy,Nat.cast_add,Nat.cast_mul]
    field_simp
    ring
  constructor
  · rw [map_div₀,cy,cx,div_one]
  rw [e,AbsoluteValue.map_neg,map_div₀,map_mul,cu,ck,cx,one_mul,div_one]

lemma joint_le {D : ℕ} {z : I → ℚ} (p : 0 < D)
    (nz : ∀ i, z i ≠ 0) (no : ∀ i, z i ≠ 1)
    (h : ∀ v : FinPlace ℚ, v.abv (D:ℚ)=1 → ∀ i,
      v.abv (z i)=1 ∧ v.abv (1-z i)=1) :
    mean (jointRad z) ≤ log (D:ℝ) := by
  have l : rad D ≤ D := Nat.le_of_dvd p UniqueFactorizationMonoid.radical_dvd_self
  apply le_trans _ ((cost_rad p).trans (Real.log_le_log
    (by exact_mod_cast Nat.radical_pos D) (by exact_mod_cast l)))
  apply (light_jointRad nz no).hasMean.le (fee_mean (by exact_mod_cast p.ne'))
  intro v
  unfold jointRad
  split
  · exact fee_nn ..
  next hv =>
    cases v with
    | inf v => exact (show step (Place.inf v) = 0 from rfl).le.trans (fee_nn ..)
    | fin v =>
      have hn : (Place.fin v).abv (D:ℚ) ≠ 1 := fun hD => hv (h v hD)
      exact (fee_eq hn).symm.le

#print axioms units
#print axioms joint_le
end
end SigmaProgression

/-! Comparison between the joint radical and individual heights with a uniform power saving. -/

namespace SigmaProgression
noncomputable section
open Finset
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry ArithmeticJacobian
open OAI.NumberTheory.Vojta.Unbounded LinearForms
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaUltralog
open Real (log)

variable {x y u k s n m d H L N A B : ℕ} {I : Type} [Fintype I]

lemma log_bound (px : 0 < x) (h : x ≤ B^m) : log (x:ℝ) ≤ m*log (B:ℝ) := by
  have l := Real.log_le_log (show 0 < (x:ℝ) by positivity) (show (x:ℝ) ≤ ((B^m:ℕ):ℝ) by exact_mod_cast h)
  rwa [Nat.cast_pow,Real.log_pow] at l

def loss (m : ℕ) : ℝ := 1/(2*m)

lemma save {z : ℚ} {a w : ℕ} (pm : 0 < m) (pB : 0 < B) (pa : 0 < a) (pw : 0 < w)
    (aw : B*w ≤ a) (cap : a ≤ B^m) (e : height z = log (a:ℝ)) :
    log (w:ℝ) + log (B:ℝ)/2 ≤ (1-loss m)*height z := by
  rw [e]
  have h := Real.log_le_log (show 0 < (B:ℝ)*w by positivity)
    (show (B:ℝ)*w ≤ (a:ℝ) by exact_mod_cast aw)
  rw [Real.log_mul (by positivity) (by positivity)] at h
  have h' := mul_le_mul_of_nonneg_left (log_bound pa cap) (show 0 ≤ loss m by unfold loss; positivity)
  rw [show loss m*(m*log (B:ℝ))=log (B:ℝ)/2 by unfold loss; field_simp] at h'
  linarith

lemma joint_sum (z : I → ℚ) (w : I → ℕ) (px : 0 < x) (pu : 0 < u)
    (pw : ∀ i, 0 < w i) (nz : ∀ i, z i ≠ 0) (no : ∀ i, z i ≠ 1)
    (h : ∀ i, ∃ y k : ℕ, y=x+u*k ∧ k ∣ w i ∧ y ∣ x*(w i)^2 ∧ z i=(y:ℚ)/x) :
    mean (jointRad z) ≤ log (x:ℝ) + log (u:ℝ) + ∑ i, log (w i:ℝ) := by
  let D := x*u*∏ i, w i
  have pp : 0 < ∏ i, w i := prod_pos (fun i _ => pw i)
  have pD : 0 < D := Nat.mul_pos (Nat.mul_pos px pu) pp
  apply le_trans (b:=log (D:ℝ))
  · apply joint_le pD nz no
    intro v e i
    obtain ⟨y,k,hy,hk,hd,ez⟩ := h i
    rw [ez]
    exact units (w:=w i) v e px ((dvd_mul_right x u).trans (dvd_mul_right ..))
      ((dvd_mul_left u x).trans (dvd_mul_right ..))
      ((dvd_prod_of_mem w (mem_univ i)).trans (dvd_mul_left ..)) hy hk hd
  unfold D
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity),Nat.cast_prod,
    Real.log_prod (fun i _ => by exact_mod_cast (pw i).ne')]

#print axioms log_bound
#print axioms save
#print axioms joint_sum
end
end SigmaProgression

/-! An exceptional polynomial cannot cover a large Cartesian grid. This yields a tuple inequality uniform in the finite set. -/

namespace SigmaProgression
noncomputable section
open Finset
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry ArithmeticJacobian
open OAI.NumberTheory.Vojta.Unbounded LinearForms
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaUltralog
open Real (log)

variable {x y u k s n m d H L N A B : ℕ} {I : Type} [Fintype I]

lemma grid {P : MvPolynomial I ℚ} (hP : P ≠ 0) (S : Finset ℚ) (h : P.totalDegree < S.card) :
    ∃ z : I → ℚ, (∀ i, z i ∈ S) ∧ MvPolynomial.aeval z P ≠ 0 := by
  obtain ⟨t,ht,eq⟩ := exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr hP)
    (fun s => s.sum (fun _ e => e))
  have de : P.totalDegree=Finsupp.degree t := by
    rw [Finsupp.degree_apply]
    exact eq
  have c := MvPolynomial.mem_support_iff.mp ht
  obtain ⟨z,p,q⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero
    P t c de (fun _ => S) (fun i => (Finsupp.le_degree i t).trans_lt (de ▸ h))
  exact ⟨z,p,by rw [MvPolynomial.aeval_eq_eval]; exact q⟩

theorem choose_joint (I : Type) [Fintype I] {η : ℝ} (hp : 0 < η) :
    ∃ A C : ℕ, ∀ B : ℕ, A ≤ B → ∀ S : Finset ℚ, C < S.card →
      (∀ z ∈ S, z ≠ 0 ∧ z ≠ 1) →
      ∃ z : I → ℚ, (∀ i, z i ∈ S) ∧
        (1-η)*∑ i, height (z i) < mean (jointRad z) + log (B:ℝ) := by
  obtain ⟨P,hP,bound⟩ := jointRadicalBound I η hp
  obtain ⟨D,hd⟩ := bound 1 one_pos
  obtain ⟨A,ha⟩ := exists_nat_gt (Real.exp (D * OAI.NumberTheory.Vojta.Unbounded.cost 1 ℚ))
  refine ⟨A,P.totalDegree,?_⟩
  intro B hb S hs h
  have he := ha.trans_le (show (A:ℝ) ≤ B by exact_mod_cast hb)
  obtain ⟨z,p,q⟩ := grid hP S hs
  have t := hd ℚ z q (fun i => (h _ (p i)).1) (fun i => (h _ (p i)).2)
  exact ⟨z,p,t.trans_lt (add_lt_add_right ((Real.lt_log_iff_exp_lt
    ((Real.exp_pos _).trans he)).mpr he) _)⟩

#print axioms grid
#print axioms choose_joint
end
end SigmaProgression

/-! Arbitrarily large ratios between the square prime and the index force uniformly bounded occupancy. -/

namespace SigmaProgression
noncomputable section
open Finset
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry ArithmeticJacobian
open OAI.NumberTheory.Vojta.Unbounded LinearForms
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaUltralog
open Real (log)

variable {x y u k s n m d H L N A B : ℕ} {I : Type} [Fintype I]

def Hit (x u B m y : ℕ) : Prop := y ≤ B^m ∧
  ∃ k s : ℕ, 0 < k ∧ y=x+u*k ∧ s.Prime ∧ B*k < s ∧ s.Coprime u ∧ s^2 ∣ y

lemma clean (hx : 0 < x) (hu : 0 < u) (h : Hit x u B m y) :
    (y:ℚ)/x ≠ 0 ∧ (y:ℚ)/x ≠ 1 := by
  obtain ⟨_,k,_,hk,rfl,_⟩ := h
  have hy : (x:ℚ) < ↑(x+u*k) := by exact_mod_cast Nat.lt_add_of_pos_right (Nat.mul_pos hu hk)
  exact ⟨by positivity,ne_of_gt ((one_lt_div (by positivity)).mpr hy)⟩

lemma charge (hx : 0 < x) (pm : 0 < m) (pB : 0 < B) {z : ℚ}
    (h : ∃ y : ℕ, Hit x u B m y ∧ (y:ℚ)/x=z) :
    ∃ w : ℕ, 0 < w ∧ log (w:ℝ) + log (B:ℝ)/2 ≤ (1-loss m)*height z ∧
      ∃ y k : ℕ, y=x+u*k ∧ k ∣ w ∧ y ∣ x*w^2 ∧ z=(y:ℚ)/x := by
  obtain ⟨y,⟨l,k,s,hk,e,p,g,c,q⟩,rfl⟩ := h
  have ks : k < s := (Nat.le_mul_of_pos_left k pB).trans_lt g
  obtain ⟨a,w,pa,ay,pw,d,t,v,r⟩ := pay hx hk g.le ks e p c q
  exact ⟨w,pw,save pm pB pa pw t (ay.trans l) r,y,k,e,d,v,rfl⟩

lemma forced (hx : 0 < x) (hu : 0 < u) (pm : 0 < m) (pB : 0 < B)
    (cx : x ≤ B^m) (cu : u ≤ B^m) (z : Fin (4*m+2) → ℚ)
    (h : ∀ i, ∃ y : ℕ, Hit x u B m y ∧ (y:ℚ)/x=z i) :
    mean (jointRad z) + log (B:ℝ) ≤ (1-loss m)*∑ i, height (z i) := by
  have nz (i) : z i ≠ 0 ∧ z i ≠ 1 := by
    obtain ⟨y,l,e⟩ := h i
    rw [←e]
    exact clean hx hu l
  choose w pw l data using fun i => charge hx pm pB (h i)
  have j := joint_sum z w hx hu pw (fun i => (nz i).1) (fun i => (nz i).2) data
  have r := sum_le_sum (s:=univ) fun i _ => l i
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at r
  push_cast at r
  linarith [log_bound hx cx,log_bound hu cu]

theorem short (pm : 0 < m) :
    ∃ A C : ℕ, ∀ B : ℕ, A ≤ B → ∀ x u : ℕ, 0 < x → 0 < u → x ≤ B^m → u ≤ B^m →
      ∀ T : Finset ℕ, (∀ y ∈ T, Hit x u B m y) → T.card ≤ C := by
  obtain ⟨A,C,r⟩ := choose_joint (Fin (4*m+2)) (show 0 < loss m by unfold loss; positivity)
  refine ⟨A+1,C,?_⟩
  intro B hb x u hx hu cx cu T hT
  by_contra! hc
  let S := T.image fun y : ℕ => (y:ℚ)/x
  have c : S.card=T.card := by
    apply card_image_of_injective
    exact fun i j e => Nat.cast_injective (div_left_inj' (by positivity : (x:ℚ) ≠ 0) |>.mp e)
  have h (z) (p : z ∈ S) : ∃ y : ℕ, Hit x u B m y ∧ (y:ℚ)/x=z := by
    obtain ⟨y,o,e⟩ := mem_image.mp p
    exact ⟨y,hT y o,e⟩
  obtain ⟨z,p,t⟩ := r B (by omega) S (hc.trans_eq c.symm) (by
    intro z l
    obtain ⟨y,o,rfl⟩ := h z l
    exact clean hx hu o)
  exact t.not_ge (forced hx hu pm (by omega) cx cu z (fun i => h _ (p i)))

#print axioms clean
#print axioms charge
#print axioms forced
#print axioms short
end
end SigmaProgression

/-! Cut the index interval into B buckets. Within a bucket translate to its smallest occupied index. -/

namespace SigmaProgression
noncomputable section
open Finset
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry ArithmeticJacobian
open OAI.NumberTheory.Vojta.Unbounded LinearForms
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaUltralog
open Real (log)

variable {x y u k s n m d H L N A B : ℕ} {I : Type} [Fintype I]

def Spotted (u N y : ℕ) := ∃ s : ℕ, s.Prime ∧ N < s ∧ s.Coprime u ∧ s^2 ∣ y

lemma width {i j : ℕ} (h : B*i/(N+1)=B*j/(N+1)) : B*(i-j) ≤ N := by
  have v := Nat.lt_mul_div_succ (B*i) (Nat.succ_pos N)
  rw [Nat.succ_eq_add_one,h,mul_add,mul_one] at v
  have w := Nat.mul_div_le (B*j) (N+1)
  rw [Nat.mul_sub]
  omega

theorem buckets (pm : 0 < m) :
    ∃ A C : ℕ, ∀ B : ℕ, A ≤ B → ∀ N x u : ℕ, 0 < u →
      ∀ T : Finset ℕ, (∀ i ∈ T, i ≤ N ∧ 0 < x+u*i ∧ x+u*i ≤ B^m ∧ Spotted u N (x+u*i)) →
      T.card ≤ C*B := by
  obtain ⟨A,C,density⟩ := short pm
  refine ⟨A+1,C+1,?_⟩
  intro B hb N x u hu T h
  have maps (i) (hi : i ∈ T) : B*i/(N+1) ∈ range B := by
    rw [mem_range,Nat.div_lt_iff_lt_mul (Nat.succ_pos N)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (h i hi).1) (by omega)
  apply le_trans (card_le_mul_card_image_of_maps_to maps (C+1) ?_) (by rw [card_range])
  intro b _
  let S := T.filter (fun i => B*i/(N+1)=b)
  change S.card ≤ C+1
  rcases S.eq_empty_or_nonempty with l|l
  · simp [l]
  let j := S.min' l
  have lj : j ∈ S := S.min'_mem l
  obtain ⟨tj,ej⟩ := mem_filter.mp lj
  obtain ⟨_,pj,cj,_⟩ := h j tj
  rw [←card_erase_add_one lj]
  apply Nat.add_le_add_right
  rcases (S.erase j).eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  have left (a : ℕ) (ha : a ∈ S.erase j) : j < a := by
    obtain ⟨ne,mem⟩ := mem_erase.mp ha
    exact (min'_le S a mem).lt_of_ne ne.symm
  have cu : u ≤ B^m := by
    have z := (h i (mem_filter.mp (mem_erase.mp hi).2).1).2.2.1
    exact (Nat.le_mul_of_pos_right u (Nat.zero_lt_of_lt (left i hi))).trans (by omega)
  have inj : Function.Injective (fun i : ℕ => x+u*i) :=
    fun _ _ h' => Nat.eq_of_mul_eq_mul_left hu (Nat.add_left_cancel h')
  rw [←card_image_of_injective _ inj]
  apply density B (by omega) _ u pj hu cj cu
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨ta,ea⟩ := mem_filter.mp (mem_erase.mp ha).2
  obtain ⟨_,_,ca,s,p,g,c,v⟩ := h a ta
  refine ⟨ca,a-j,s,Nat.sub_pos_of_lt (left a ha),?_,p,(width (ea.trans ej.symm)).trans_lt g,c,v⟩
  rw [add_assoc,←mul_add,Nat.add_sub_of_le (left a ha).le]

#print axioms width
#print axioms buckets
end
end SigmaProgression

/-! For every fixed power box, at most N^o(1) terms of any N-step progression have a prime square beyond the index scale, coprime to the step. -/

namespace SigmaProgression
noncomputable section
open Finset
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry ArithmeticJacobian
open OAI.NumberTheory.Vojta.Unbounded LinearForms
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaUltralog
open Real (log)

variable {x y u k s n m d H L N A B : ℕ} {I : Type} [Fintype I]

theorem progression (m H : ℕ) (pm : 0 < m) (ph : 0 < H) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ x u : ℕ, 0 < u → ∀ T : Finset ℕ,
      (∀ i ∈ T, i ≤ N ∧ 0 < x+u*i ∧ x+u*i ≤ N^m ∧ Spotted u N (x+u*i)) → T.card^H ≤ N := by
  let d := 2*H
  have pd : 0 < d := by unfold d; omega
  obtain ⟨A,C,e⟩ := buckets (show 0 < 2*d*m by positivity)
  refine ⟨(A+C+2)^d,?_⟩
  intro N l x u hu T h
  let B := d.nthRoot N
  have a : A+C+2 ≤ B := (Nat.le_nthRoot_iff pd.ne').mpr l
  have r : B^d ≤ N := Nat.pow_nthRoot_le (Or.inl pd.ne')
  have b : B+1 ≤ B^2 := by nlinarith
  have w : N ≤ B^(2*d) := by
    rw [pow_mul]
    exact (Nat.lt_pow_nthRoot_add_one pd.ne' N).le.trans (Nat.pow_le_pow_left b _)
  have t : N^m ≤ B^(2*d*m) := by rw [pow_mul]; exact Nat.pow_le_pow_left w m
  have hT : T.card ≤ C*B := by
    apply e B (by omega) N x u hu
    intro i hi
    obtain ⟨p,q,y,s⟩ := h i hi
    exact ⟨p,q,y.trans t,s⟩
  have cB : C ≤ B := by omega
  apply le_trans _ r
  unfold d
  rw [pow_mul,sq]
  exact Nat.pow_le_pow_left (hT.trans (Nat.mul_le_mul_right B cB)) H

#print axioms progression
end
end SigmaProgression

/-! For two fixed bases the first multipliers lie in one residue class. After two transitions a single increment is the product of the two cyclotomic factors. -/

namespace SigmaProgression
noncomputable section
open Finset
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry ArithmeticJacobian
open OAI.NumberTheory.Vojta.Unbounded LinearForms
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaUltralog
open Real (log)

variable {x y u k s n m d H L N A B : ℕ} {I : Type} [Fintype I]

open SigmaThreeMin
variable {q a r b c t v w i j : ℕ}

lemma spacing (h : Step N q a r b) (g : Step N q v r w) (tr : r%3=2)
    (av : a ≤ v) :
    v=a+r^2*((v-a)/r^2) ∧ (v-a)/r^2 ≤ N ∧ w=b+phi q*((v-a)/r^2) := by
  have p := h.dst.qp
  have em := Link.back (show Link q r a b from h.eq) (show Link q r v w from g.eq)
    (show b ≡ w [MOD 1] by rw [Nat.ModEq]; omega)
    (by simpa using (disjoint p tr q).pow_left 2)
  rw [one_mul] at em
  have e : v=a+r^2*((v-a)/r^2) := by
    rw [Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' av).mp em),Nat.add_sub_of_le av]
  refine ⟨e,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (pow_pos p.pos 2)
    have l : N^3 ≤ r^2*N := by
      rw [show N^3=N^2*N by ring]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.dst.lq.le 2)
    have u := g.src.other.trans l
    omega
  apply Nat.eq_of_mul_eq_mul_right (pow_pos p.pos 2)
  have ev := g.eq
  rw [e] at ev
  linear_combination ev - h.eq

lemma advance (h : Step N q a r b) (g : Step N q v r w) (tr : r%3=2)
    (av : a ≤ v) (l : Step N r b s c) (l' : Step N r w i j) :
    j*i^2=c*s^2+(phi q*phi r)*((v-a)/r^2) := by
  have e := l'.eq
  rw [(spacing h g tr av).2.2] at e
  linear_combination e - l.eq

lemma spot (h : Step N r b s c) (ts : s%3=2) (q : ℕ) :
    Spotted (phi q*phi r) N (c*s^2) := by
  have p := h.dst.qp
  exact ⟨s,p,h.dst.lq,(disjoint p ts q).mul_right (disjoint p ts r),dvd_mul_left ..⟩

#print axioms spacing
#print axioms advance
#print axioms spot
end
end SigmaProgression

/-! Two observed bases now suffice, with no information about the value of the third minimum. -/

namespace SigmaProgression
noncomputable section
open Finset
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry ArithmeticJacobian
open OAI.NumberTheory.Vojta.Unbounded LinearForms
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaUltralog
open Real (log)

variable {x y u k s n m d H L N A B : ℕ} {I : Type} [Fintype I]

open SigmaThreeMin
variable {q a r b c t v w i j : ℕ}

theorem qq (H : ℕ) (ph : 0 < H) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ q r : ℕ, ∃ S : Finset (ℕ × ℕ), S.card^H ≤ N ∧
      ∀ a b s c, Step N q a r b → Step N r b s c → r%3=2 → s%3=2 → (q,a) ∈ S := by
  obtain ⟨L,f⟩ := progression 5 H (by decide) ph
  refine ⟨L,?_⟩
  intro N l q r
  let T := (range (N^3+1)).filter fun a => ∃ b s c, Step N q a r b ∧ Step N r b s c ∧
    r%3=2 ∧ s%3=2
  refine ⟨T.image (fun a => (q,a)),?_,?_⟩
  · apply le_trans (Nat.pow_le_pow_left card_image_le H)
    rcases T.eq_empty_or_nonempty with e|hn
    · rw [e,card_empty,Nat.zero_pow ph]
      exact Nat.zero_le _
    let a := T.min' hn
    have z : a ∈ T := T.min'_mem hn
    obtain ⟨b,s,c,h,g,mr,_⟩ := (mem_filter.mp z).2
    let enc (v : ℕ) := (v-a)/r^2
    have eq (v : ℕ) (hv : v ∈ T) : v=a+r^2*enc v := by
      obtain ⟨w,_,_,t,_⟩ := (mem_filter.mp hv).2
      exact (spacing h t mr (min'_le _ _ hv)).1
    have inj : Set.InjOn enc T := by
      intro v hv w hw ev
      exact (eq v hv).trans ((congrArg (fun k => a+r^2*k) ev).trans (eq w hw).symm)
    rw [←card_image_iff.mpr inj]
    have p : 0 < phi q*phi r := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    apply f N l (c*s^2) (phi q*phi r) p
    intro k hk
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
    obtain ⟨w,i,j,t,o,_,mi⟩ := (mem_filter.mp hv).2
    have av : a ≤ v := min'_le T v hv
    refine ⟨(spacing h t mr av).2.1,?_⟩
    unfold enc
    rw [←advance h t mr av g o]
    exact ⟨Nat.mul_pos o.dst.ap.pos (pow_pos o.dst.qp.pos 2),o.dst.cap,spot o mi q⟩
  intro a b s c h g r2 s2
  exact mem_image.mpr ⟨a,mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le h.src.other),b,s,c,h,g,r2,s2⟩,rfl⟩

#print axioms qq
end
end SigmaProgression

/-! Two consecutive observed minima suffice in every orientation, at the price of using the joint radical theorem for the base-base case. -/

namespace SigmaProgression
noncomputable section
open Finset
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry ArithmeticJacobian
open OAI.NumberTheory.Vojta.Unbounded LinearForms
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaUltralog
open Real (log)

variable {x y u k s n m d H L N A B : ℕ} {I : Type} [Fintype I]

open SigmaThreeMin
variable {q a r b c t v w i j : ℕ}

lemma add_small {a b H N : ℕ} (u : a^(2*H) ≤ N) (v : b^(2*H) ≤ N) (w : 2^(2*H) ≤ N) :
    (a+b)^H ≤ N := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,mul_comm H]
  have s : max a b ^ (2*H) ≤ N := by
    rcases le_total a b with h|h
    · simpa [max_eq_right h] using v
    simpa [max_eq_left h] using u
  have r := Nat.pow_le_pow_left (show a+b ≤ 2*max a b by omega) (2*H)
  rw [mul_pow] at r
  exact r.trans (by rw [sq]; exact Nat.mul_le_mul w s)

theorem two (h : ℕ) (p : 0 < h) :
    ∃ T : ℕ, ∀ N ≥ T, ∀ x y : ℕ,
      ∃ S : Finset (ℕ × ℕ), S.card^h ≤ N ∧
        ∀ q a r b s c, Step N q a r b → Step N r b s c → r%3=2 → s%3=2 →
          min q a=x → min r b=y → (q,a) ∈ S := by
  obtain ⟨L,sl⟩ := slow (2*h) (by omega)
  obtain ⟨M,ql⟩ := qq (2*h) (by omega)
  refine ⟨max (L+M+37) (2^(2*h)),?_⟩
  intro N l x y
  obtain ⟨l,k0⟩ := max_le_iff.mp l
  have n : 36 < N := by omega
  obtain ⟨U,hU,f⟩ := aa n x y
  obtain ⟨V,hV,g⟩ := aq n x y
  obtain ⟨W,hW,d⟩ := qa N x y
  obtain ⟨X,hX,e⟩ := ql N (by omega) x y
  refine ⟨U ∪ V ∪ W ∪ X,?_,?_⟩
  · have a := card_union_le U V
    have b := card_union_le (U ∪ V) W
    have r := card_union_le (U ∪ V ∪ W) X
    have t := add_small (sl N (by omega)) hX k0
    exact (Nat.pow_le_pow_left (by omega) h).trans t
  intro q a r b s c z z' u v e1 e2
  subst x y
  simp only [mem_union]
  rcases le_total a q with m|m <;> rcases le_total b r with k|k
  · simp only [min_eq_right m,min_eq_right k] at f
    exact .inl (.inl (.inl (f q r z)))
  · simp only [min_eq_right m,min_eq_left k] at g
    exact .inl (.inl (.inr (g q b z m)))
  · simp only [min_eq_left m,min_eq_right k] at d
    exact .inl (.inr (d a r z))
  simp only [min_eq_left m,min_eq_left k] at e
  exact .inr (e a b s c z z' u v)

#print axioms add_small
#print axioms two
end
end SigmaProgression

/-! The two-minimum theorem, stated without auxiliary definitions. The third row is assumed to exist but neither of its primes is prescribed. -/

namespace SigmaProgression
noncomputable section
open Finset
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry ArithmeticJacobian
open OAI.NumberTheory.Vojta.Unbounded LinearForms
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaUltralog
open Real (log)

variable {x y u k s n m d H L N A B : ℕ} {I : Type} [Fintype I]

open SigmaThreeMin
variable {q a r b c t v w i j : ℕ}

theorem list_bound :
    ∀ h : ℕ, 0 < h → ∃ T : ℕ, ∀ N ≥ T, ∀ x y : ℕ,
    ∃ S : Finset (ℕ × ℕ), S.card^h ≤ N ∧
    ∀ q a r b s c : ℕ,
      q.Prime → a.Prime → r.Prime → b.Prime → s.Prime → c.Prime →
      N < q → N < a → N < r → N < b → N < s → N < c →
      a*q^2 ≤ N^5 → b*r^2 ≤ N^5 → c*s^2 ≤ N^5 →
      r%3=2 → s%3=2 →
      b*r^2+1=(a+1)*(q^2+q+1) → c*s^2+1=(b+1)*(r^2+r+1) →
      min q a=x → min r b=y → (q,a) ∈ S := by
  intro h p
  obtain ⟨T,v⟩ := two h p
  refine ⟨T,?_⟩
  intro N n x y
  obtain ⟨S,l,w⟩ := v N n x y
  refine ⟨S,l,?_⟩
  intro q a r b s c pq pa pr pb ps pc nq na nr nb ns nc a1 a2 a3 m m' e e'
  have u : Row N r b := ⟨pr,pb,nr,nb,a2⟩
  exact w q a r b s c ⟨⟨pq,pa,nq,na,a1⟩,u,e⟩ ⟨u,⟨ps,pc,ns,nc,a3⟩,e'⟩ m m'

#print axioms list_bound
end
end SigmaProgression
