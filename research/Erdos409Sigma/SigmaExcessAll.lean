import SigmaCopiesAll
import SigmaSumAll

/-! The archived finite and real logarithmic contributions recover the rational height. -/

namespace SigmaExcess
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {x y : ℚ} {a b r s : ℕ} {C : ℝ} {I : Type}

lemma parts (x : ℚ) (v : Place ℚ) :
    |log (v.abv x)| + log (v.abv x) = 2 * (localDen x v + arch v (size x)) := by
  have h (a : ℝ) : |a|+a=2*max 0 a := by
    rcases le_total 0 a with l|l
    · rw [abs_of_nonneg l,max_eq_right l];ring
    rw [abs_of_nonpos l,max_eq_left l];ring
  rw [h]
  cases v with
  | inf v =>
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),real_log,localDen,zero_add,size]
  | fin v =>
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h)),add_zero,
      Place.abv_fin,localDen]

lemma split_height (x : ℚ) : height x=den x+size x := by
  have h := (log_mean x).add (hasMean_log x)
  have g := ((den_mean x).add (hasMean_arch (P:=Place ℚ) (size x))).const_mul 2
  have l := h.le g (fun v => (parts x v).le)
  have m := g.le h (fun v => (parts x v).ge)
  linarith

#print axioms parts
#print axioms split_height
end
end SigmaExcess

/-! For reduced fractions the finite contribution is exactly the logarithm of the denominator. -/

namespace SigmaExcess
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {x y : ℚ} {a b r s : ℕ} {C : ℝ} {I : Type}

theorem den_eq (x : ℚ) : den x=SigmaDenominators.cost x := by
  have h := split_height x
  rw [SigmaLookup.height_log,size] at h
  unfold SigmaDenominators.cost
  by_cases n : x=0
  · subst x
    simpa using h.symm
  have p := Rat.num_ne_zero.mpr n
  have d := x.den_pos
  have w : log (x:ℝ)=log (x.num.natAbs:ℝ)-log x.den := by
    rw [Rat.cast_def,Real.log_div (by exact_mod_cast p) (by positivity),
      Nat.cast_natAbs,Int.cast_abs,Real.log_abs]
  rw [w] at h
  rcases le_total x.num.natAbs x.den with l|l
  · have j := Real.log_le_log (show 0<(x.num.natAbs:ℝ) by positivity)
      (show (x.num.natAbs:ℝ)≤ x.den by exact_mod_cast l)
    rw [max_eq_right l,max_eq_left (sub_nonpos.mpr j),add_zero] at h
    exact h.symm
  have j := Real.log_le_log (show 0<(x.den:ℝ) by positivity)
    (show (x.den:ℝ)≤ x.num.natAbs by exact_mod_cast l)
  rw [max_eq_left l,max_eq_right (sub_nonneg.mpr j)] at h
  linarith

def excess (x y : ℚ) := den y-2*den x+max 0 (size y-size x)
def earn (x y : ℚ) (v : Place ℚ) :=
  localDen y v-2*localDen x v+arch v (max 0 (size y-size x))

lemma earn_mean (x y : ℚ) : HasMean (earn x y) (excess x y) :=
  ((den_mean y).sub ((den_mean x).const_mul _)).add (hasMean_arch _)

theorem control (x y : ℚ) :
    SigmaDenominators.cost y≤ excess x y+2*SigmaDenominators.cost x ∧
    height y≤ height x+excess x y+SigmaDenominators.cost x := by
  rw [split_height,split_height,←den_eq,←den_eq,excess]
  constructor
  · linarith only [le_max_left (0:ℝ) (size y-size x)]
  linarith only [le_max_right (0:ℝ) (size y-size x)]

#print axioms den_eq
#print axioms earn_mean
#print axioms control
end
end SigmaExcess

/-! A logarithmic derivative detects both types of positive excess, with the local penalty already deducted. -/

namespace SigmaExcess
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {x y : ℚ} {a b r s : ℕ} {C : ℝ} {I : Type}

def income (p d : ℚ) (v : Place ℚ) := log (v.abv d)-fee p v

lemma ratio (nx : x≠0) (ny : y≠0) (h : 0< size y-size x) :
    size y-size x≤ log ((y/x:ℚ):ℝ) := by
  have p := size_nn x
  have e : size y=log (y:ℝ) := max_eq_right
    (le_of_lt ((lt_max_iff.mp (lt_of_le_of_lt p (sub_pos.mp h))).resolve_left (lt_irrefl _)))
  rw [e,Rat.cast_div,Real.log_div (by exact_mod_cast ny) (by exact_mod_cast nx)]
  exact sub_le_sub_left (le_max_right ..) _

lemma test (nx : x≠0) (ny : y≠0) (v : Place ℚ) (h : 0< earn x y v) :
    earn x y v≤ income x (y/x) v := by
  cases v with
  | fin w =>
    have z : earn x y (.fin w)=delta x (y/x) (.fin w) := by
      rw [earn,arch_eq_zero (by exact (show ¬(Place.fin w).IsInf from by intro h; cases h)),
        add_zero,delta,mul_div_cancel₀ _ nx]
    rw [z] at h ⊢
    exact local_gain _ nx (div_ne_zero ny nx) h
  | inf w =>
    have z : earn x y (.inf w)=max 0 (size y-size x) := by
      rw [earn,localDen,localDen,arch_eq (by exact (show (Place.inf w).IsInf from rfl))]
      ring
    have f : fee x (.inf w)=0 := le_antisymm (penalty_le _ _) (fee_nn _ _)
    rw [z] at h ⊢
    have p := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
    rw [income,f,sub_zero,real_log,max_eq_right p.le]
    exact ratio nx ny p

#print axioms ratio
#print axioms test
end
end SigmaExcess

/-! At a finite place the input or the next state pays for its support after scaling by the next prime. -/

namespace SigmaExcess
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {x y : ℚ} {a b r s : ℕ} {C : ℝ} {I : Type}

lemma fee_ord (w : FinPlace ℚ) {n : ℕ} (h : 0< n) : fee (n:ℚ) w.place≤ ord w n := by
  by_cases e : w.abv (n:ℚ)=1
  · rw [fee_zero (v:=w.place) e]
    exact ord.nonneg ..
  exact (penalty_le ..).trans (ord.nonunit w (by exact_mod_cast h.ne')
    (by simpa only [Int.cast_natCast] using e))

lemma initial (w : FinPlace ℚ) (h : 0< a) (e : w.abv (r:ℚ)=1) :
    0≤ income a ((r:ℚ)/a) w.place := by
  have p := w.abv.pos (show (a:ℚ)≠0 by exact_mod_cast h.ne')
  rw [income,sub_nonneg,show w.place=Place.fin w from rfl,Place.abv_fin,map_div₀,e,
    Real.log_div one_ne_zero p.ne',Real.log_one,zero_sub,←Int.cast_natCast (R:=ℚ) a]
  rw [Int.cast_natCast]
  simpa only [ord,Int.cast_natCast] using fee_ord w h

lemma square (w : FinPlace ℚ) (rp : 0< r) (bp : 0< b) (sp : 0< s)
    (cop : r.Coprime s) (e : w.abv (r:ℚ)≠1) :
    0≤ income ((b:ℚ)*r^2) ((r:ℚ)*(s/((b:ℚ)*r^2))) w.place := by
  have d := SigmaRank.ord_strict (P:=w) (z:=(r:ℤ)) (by omega)
    (by simpa only [Int.cast_natCast] using e)
  have z := SigmaRank.unit_nat d sp cop
  have h := (SigmaRank.fee_bound ((b:ℚ)*r^2) w.place).trans
    (ord.nonunit w (x:=(r:ℤ)) (by omega) (by simpa only [Int.cast_natCast] using e))
  have pr := w.abv.pos (show (r:ℚ)≠0 by exact_mod_cast rp.ne')
  have pb := w.abv.pos (show (b:ℚ)≠0 by exact_mod_cast bp.ne')
  have u := ord.nonneg w (b:ℤ)
  rw [ord,Int.cast_natCast] at h u
  rw [income,sub_nonneg,show w.place=Place.fin w from rfl,Place.abv_fin,
    map_mul,map_div₀,map_mul,map_pow,z,Real.log_mul pr.ne' (by positivity),
    Real.log_div one_ne_zero (by positivity),Real.log_mul pb.ne' (by positivity),
    Real.log_one,Real.log_pow]
  rw [show w.place=Place.fin w from rfl] at h
  norm_num only [Nat.cast_ofNat]
  linarith only [h,u]

#print axioms fee_ord
#print axioms initial
#print axioms square
end
end SigmaExcess

/-! Three choices per sample. The base differential is the ordinary differential of the input. -/

namespace SigmaExcess
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {x y : ℚ} {a b r s : ℕ} {C : ℝ} {I : Type}

abbrev Chart := Option Bool

def point {K : Type} (a p x : K) : Chart → K
  | none => a
  | some false => p
  | some true => x

def mult {K : Type} [Field K] (a p s x y : K) : Chart → K
  | none => 1/a
  | some false => s/p
  | some true => y/x

lemma archimedean (w : NumberField.InfinitePlace ℚ) (ap : 0< a) (rp : 0< r)
    (z : (a:ℝ)≤ C*r) :
    -log C≤ income a ((r:ℚ)*(1/a)) (.inf w) := by
  have cp : 0< C := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) z) (by positivity)
  have h := Real.log_le_log (by positivity) z
  have f : fee (a:ℚ) (.inf w)=0 := le_antisymm (penalty_le _ _) (fee_nn _ _)
  rw [income,f,sub_zero,real_log,←mul_div_assoc,mul_one,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_natCast,Real.log_div (by positivity) (by positivity)]
  rw [Real.log_mul cp.ne' (by positivity)] at h
  linarith

theorem choose (v : Place ℚ) (ap : 0< a) (rp : 0< r) (bp : 0< b) (sp : 0< s)
    (cop : r.Coprime s) (cp : 1≤ C) (z : (a:ℝ)≤ C*r) (nx : x≠0) (ny : y≠0) :
    ∃ t : Chart, earn x (r*y) v-arch v (log C)≤
      income (point (a:ℚ) ((b:ℚ)*r^2) x t) ((r:ℚ)*mult (a:ℚ) ((b:ℚ)*r^2) s x y t) v := by
  rcases lt_or_ge 0 (earn x (r*y) v) with h|h
  · refine ⟨some true,?_⟩
    have c : 0≤ arch v (log C) := by
      cases v with
      | inf w =>
        rw [arch_eq (by exact (show (Place.inf w).IsInf from rfl))]
        exact Real.log_nonneg cp
      | fin w =>
        rw [arch_eq_zero (by exact (show ¬(Place.fin w).IsInf from by intro h; cases h))]
    rw [point,mult,←mul_div_assoc]
    exact (sub_le_self _ c).trans (test nx (mul_ne_zero (by positivity) ny) v h)
  cases v with
  | inf w =>
    refine ⟨none,?_⟩
    rw [arch_eq (by exact (show (Place.inf w).IsInf from rfl))]
    exact (show earn x (r*y) (.inf w)-log C≤ -log C by linarith only [h]).trans (archimedean w ap rp z)
  | fin w =>
    rw [arch_eq_zero (by exact (show ¬(Place.fin w).IsInf from by intro h; cases h)),sub_zero]
    by_cases e : w.abv (r:ℚ)=1
    · refine ⟨none,?_⟩
      rw [point,mult,←mul_div_assoc,mul_one]
      exact h.trans (initial w ap e)
    exact ⟨some false,h.trans (square w rp bp sp cop e)⟩

#print axioms archimedean
#print axioms choose
end
end SigmaExcess

/-! Rational chart data at one sample and their normalization. -/

namespace SigmaExcess
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {x y : ℚ} {a b r s : ℕ} {C : ℝ} {I : Type}
variable {A P S X Y R : ℚ} {K : Type} [Field K]

def Row (C : ℝ) (A P S X Y R : ℚ) : Prop :=
  X≠0 ∧ Y≠0 ∧ ∃ a b s r : ℕ, 0< a ∧ 0< b ∧ 0< s ∧ 0< r ∧ r.Coprime s ∧
    (a:ℝ)≤ C*r ∧ A=a ∧ P=(b:ℚ)*r^2 ∧ S=s ∧ R=r

lemma Row.ne (h : Row C A P S X Y R) (t : Chart) :
    point A P X t≠0 ∧ mult A P S X Y t≠0 ∧ R≠0 := by
  obtain ⟨x,y,a,b,s,r,ap,bp,sp,rp,_,_,rfl,rfl,rfl,rfl⟩ := h
  rcases t with _|(_|_) <;> rw [point,mult] <;> exact
    ⟨by first | assumption | positivity,div_ne_zero (by first | assumption | positivity)
      (by first | assumption | positivity),by positivity⟩

lemma Row.pick (h : Row C A P S X Y R) (cp : 1≤ C) (v : Place ℚ) :
    ∃ t : Chart, earn X (R*Y) v-arch v (log C)-log (v.abv R)≤
      log (v.abv (mult A P S X Y t))-fee (point A P X t) v := by
  have u (t : Chart) := h.ne t
  suffices w : ∃ t : Chart,earn X (R*Y) v-arch v (log C)≤
      income (point A P X t) (R*mult A P S X Y t) v by
    obtain ⟨t,f⟩ := w
    rw [income,map_mul,Real.log_mul (v.abv.pos (u t).2.2).ne'
      (v.abv.pos (u t).2.1).ne'] at f
    exact ⟨t,by linarith only [f]⟩
  obtain ⟨x,y,a,b,s,r,ap,bp,sp,rp,c,w,rfl,rfl,rfl,rfl⟩ := h
  exact choose v ap rp bp sp c cp w x y

def coords (q : K) (a p x : I → K) (t : I → Chart) :=
  Sum.elim (fun _ : Unit => q) (fun i => point (a i) (p i) (x i) (t i))

def volume [Fintype I] (a p s x y : I → K) (t : I → Chart) :=
  ∏ i, mult (a i) (p i) (s i) (x i) (y i) (t i)

#print axioms Row.ne
#print axioms Row.pick
end
end SigmaExcess

/-! Select one chart per row at each place and pay for the shared coordinate once. -/

namespace SigmaExcess
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I : Type} [Fintype I] {C : ℝ} {q : ℚ}
variable {a p s x y r : I → ℚ}

theorem together (v : Place ℚ) (cp : 1≤ C) (q : ℚ)
    (h : ∀ i, Row C (a i) (p i) (s i) (x i) (y i) (r i)) :
    ∃ t : I → Chart, (∑ i,(earn (x i) (r i*y i) v-arch v (log C)-log (v.abv (r i))))-
      fee q v ≤ log (v.abv (volume a p s x y t))-penalty v (coords q a p x t) := by
  choose t ht using fun i => (h i).pick cp v
  refine ⟨t,?_⟩
  have b := fee_le_sum 1 (coords q a p x t) (coords q a p x t)
    (fun _ => Or.inr rfl) v
  rw [fee_zero (by rw [map_one]),zero_add,Fintype.sum_sum_type,Fintype.sum_unique] at b
  simp only [coords,Sum.elim_inl,Sum.elim_inr] at b
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ht i)
  rw [Finset.sum_sub_distrib (s:=Finset.univ) (f:=fun i =>
    log (v.abv (mult (a i) (p i) (s i) (x i) (y i) (t i))))] at z
  rw [volume,map_prod,Real.log_prod (fun i _ => (v.abv.pos ((h i).ne (t i)).2.1).ne')]
  unfold coords
  linarith only [z,b]

theorem accumulate (cp : 1≤ C) (nq : q≠0)
    (h : ∀ i, Row C (a i) (p i) (s i) (x i) (y i) (r i)) {L : ℝ}
    (bound : ∀ sel : Place ℚ → I → Chart, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (volume a p s x y (sel v))) - penalty v (coords q a p x (sel v))) ≤ L) :
    (∑ i,(excess (x i) (r i*y i)-log C))-SigmaUltralog.cost q ≤ L := by
  choose sel hs using fun v => together v cp q h
  have hn (t : I → Chart) (j) : coords q a p x t j≠0 := by
    cases j with
    | inl => exact nq
    | inr i => exact ((h i).ne (t i)).1
  have hm : HasMean (fun v : Place ℚ => log (v.abv (volume a p s x y (sel v))) -
      penalty v (coords q a p x (sel v))) (∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (volume a p s x y (sel v))) - penalty v (coords q a p x (sel v)))) :=
    ⟨(finiteSupport_log _ sel).sub (finiteSupport_penalty hn sel),rfl⟩
  have g (i : I) : HasMean (fun v : Place ℚ => earn (x i) (r i*y i) v-arch v (log C)-
      log (v.abv (r i))) (excess (x i) (r i*y i)-log C) := by
    have l := ((earn_mean (x i) (r i*y i)).sub (hasMean_arch (log C))).sub (hasMean_log (r i))
    rwa [sub_zero] at l
  have t := hasMean_sum (s:=Finset.univ) (f:=fun i v => earn (x i) (r i*y i) v-arch v (log C)-
    log (v.abv (r i))) (m:=fun i => excess (x i) (r i*y i)-log C) (fun i _ => g i)
  exact (((t.sub (fee_mean nq)).le hm hs).trans (bound sel))

#print axioms together
#print axioms accumulate
end
end SigmaExcess
