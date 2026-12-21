import SigmaWalnutPaper

/-! An arithmetic valuation at infinity, and regularity of the integral closure. -/

/-! Bounded logarithmic height gives a well-defined real growth exponent at infinity. -/

namespace SigmaChestnut
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}

def index (V : ℕ → ℕ) (x : U u) (i : ℕ) := log (x.rep i:ℝ)/rate V i
def level (V : ℕ → ℕ) (x : U u) := limUnder (u:Filter ℕ) (index V x)

lemma low (q : ℚ) (d : q≠0) : -den q≤ log (q:ℝ) := by
  have h := SigmaGale.height_le d
  rw [split_height,size] at h
  linarith [le_max_left (0:ℝ) (log (q:ℝ))]

lemma high (q : ℚ) : log (q:ℝ)≤ height q := by
  rw [split_height,den_eq,size]
  exact (le_max_right ..).trans (le_add_of_nonneg_left (SigmaDenominators.cost_pos _))

lemma limit (v : x∈small (rate_top l)) (p : x≠0) :
    Tendsto (index V x) u (𝓝 (level V x)) := by
  obtain ⟨C,g⟩ := mem_bddHeight.mp v
  have b : ∀ᶠ i in u,index V x i∈Set.Icc (-C) C := by
    filter_upwards [g,(rate_top l).eventually (eventually_gt_atTop 0),away p] with i e t n
    have f : den (x.rep i)≤ height (x.rep i) := by rw [den_eq]; exact SigmaDenominators.cost_le _
    exact ⟨(le_div_iff₀ t).mpr (by rw [neg_mul];exact (neg_le_neg (f.trans e)).trans (low _ n)),
      (div_le_iff₀ t).mpr ((high _).trans e)⟩
  obtain ⟨c,_,h⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map (index V x))
    (show Set.Icc (-C) C∈u.map (index V x) from Ultrafilter.mem_coe.mp b)
  rw [Ultrafilter.coe_map] at h
  exact tendsto_nhds_limUnder ⟨c,h⟩

#print axioms index
#print axioms level
#print axioms low
#print axioms high
#print axioms limit
end
end SigmaChestnut

/-! Growth exponents add on products and a sum incurs at most a logarithm of two before normalization. -/

namespace SigmaChestnut
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}

lemma multiply (g : x∈small (rate_top l)) (h : y∈small (rate_top l)) (p : x≠0) (q : y≠0) :
    level V (x*y)=level V x+level V y := by
  have e : ∀ᶠ i in u,x.rep i*y.rep i=(x*y).rep i := by
    apply mk_eq_iff.mp
    conv_rhs => rw [←mk_rep x,←mk_rep y,←map_mul]
    rfl
  apply tendsto_nhds_unique (limit (l:=l) (mul_mem g h) (mul_ne_zero p q))
  apply ((limit (l:=l) g p).add (limit (l:=l) h q)).congr'
  filter_upwards [e,away p,away q] with i w a b
  unfold index
  rw [←w,Rat.cast_mul,Real.log_mul (by exact_mod_cast a) (by exact_mod_cast b),add_div]

lemma triangle {a b : ℝ} (z : a+b≠0) :
    log (a+b)≤ log 2+max (log a) (log b) := by
  have t := abs_add_le a b
  rw [←Real.log_abs (a+b)]
  rcases le_total |a| |b| with h|h
  · have v : 0 < |b| := by linarith [abs_pos.mpr z]
    have w := Real.log_le_log (abs_pos.mpr z) (show |a+b|≤2 * |b| by linarith)
    rw [Real.log_mul (by norm_num) v.ne',Real.log_abs b] at w
    exact w.trans (add_le_add le_rfl (le_max_right ..))
  have v : 0 < |a| := by linarith [abs_pos.mpr z]
  have w := Real.log_le_log (abs_pos.mpr z) (show |a+b|≤2 * |a| by linarith)
  rw [Real.log_mul (by norm_num) v.ne',Real.log_abs a] at w
  exact w.trans (add_le_add le_rfl (le_max_left ..))

#print axioms multiply
#print axioms triangle
end
end SigmaChestnut

/-! After scaling the logarithm the triangle inequality becomes nonarchimedean. -/

namespace SigmaChestnut
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}

lemma maximum (g : x∈small (rate_top l)) (h : y∈small (rate_top l))
    (p : x≠0) (q : y≠0) (r : x+y≠0) :
    level V (x+y)≤ max (level V x) (level V y) := by
  have e : ∀ᶠ i in u,x.rep i+y.rep i=(x+y).rep i := by
    apply mk_eq_iff.mp
    conv_rhs => rw [←mk_rep x,←mk_rep y,←map_add]
    rfl
  have f : Tendsto (fun i => log 2/rate V i) u (𝓝 0) :=
    tendsto_const_nhds.div_atTop (rate_top l)
  have w := f.add ((limit (l:=l) g p).max (limit (l:=l) h q))
  rw [zero_add] at w
  apply le_of_tendsto_of_tendsto (limit (l:=l) (add_mem g h) r) w
  filter_upwards [e,away r,(rate_top l).eventually (eventually_gt_atTop 0)] with i k n t
  have j : (x.rep i:ℝ)+y.rep i≠0 := by
    rw [←Rat.cast_add,k]
    exact_mod_cast n
  unfold index
  rw [←k,Rat.cast_add,max_div_div_right t.le,←add_div]
  exact div_le_div_of_nonneg_right (triangle j) t.le

#print axioms maximum
end
end SigmaChestnut

/-! Exponentiating the growth exponent yields a multiplicative nonarchimedean value on bounded elements. -/

namespace SigmaChestnut
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {L : Type} [Field L] {φ : L →+* U u}

def value (V : ℕ → ℕ) (x : U u) : ℝ≥0 :=
  if x=0 then 0 else ⟨exp (level V x),Real.exp_nonneg _⟩

lemma eval (V : ℕ → ℕ) (n : x≠0) :
    (value V x:ℝ)=exp (level V x) := by
  simp [value,n]
  rfl

@[simp] lemma zero (V : ℕ → ℕ) : value V (0:U u)=0 := by simp [value]

lemma mul (g : x∈small (rate_top l)) (h : y∈small (rate_top l)) :
    value V (x*y)=value V x*value V y := by
  by_cases p : x=0
  · simp [p]
  by_cases q : y=0
  · simp [q]
  apply NNReal.eq
  rw [NNReal.coe_mul,eval _ p,eval _ q,eval _ (mul_ne_zero p q),
    multiply (l:=l) g h p q,Real.exp_add]

lemma add (g : x∈small (rate_top l)) (h : y∈small (rate_top l)) :
    value V (x+y)≤ max (value V x) (value V y) := by
  by_cases p : x=0
  · simp [p]
  by_cases q : y=0
  · simp [q]
  by_cases r : x+y=0
  · simp [r]
  rw [le_max_iff,←NNReal.coe_le_coe,←NNReal.coe_le_coe,eval _ r,eval _ p,eval _ q,
    Real.exp_le_exp,Real.exp_le_exp,←le_max_iff]
  exact maximum (l:=l) g h p q r

#print axioms value
#print axioms eval
#print axioms zero
#print axioms mul
#print axioms add
end
end SigmaChestnut

/-! A field of sequences of bounded height carries the resulting valuation. -/

namespace SigmaChestnut
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {L : Type} [Field L] {φ : L →+* U u}

lemma one (l : Tendsto V u atTop) : value V (1:U u)=1 := by
  have g : (1:U u)∈small (rate_top l) := one_mem _
  have k := mul (l:=l) g g
  rw [one_mul] at k
  have a : value V (1:U u)≠0 := by
    intro e
    have t := eval V (one_ne_zero (α:=U u))
    rw [e,NNReal.coe_zero] at t
    exact (Real.exp_pos _).ne t
  exact (mul_left_cancel₀ a ((mul_one _).trans k)).symm

def valuation (φ : L →+* U u) (s : ∀ t,φ t∈small (rate_top l)) : Valuation L ℝ≥0 where
  toFun := fun t => value V (φ t)
  map_zero' := by rw [map_zero,zero]
  map_one' := by rw [map_one,one l]
  map_mul' := by
    intro a b
    rw [map_mul]
    exact mul (l:=l) (s a) (s b)
  map_add_le_max' := by
    intro a b
    rw [map_add]
    exact add (l:=l) (s a) (s b)

#print axioms one
#print axioms valuation
end
end SigmaChestnut

/-! Elements of negligible height are constants for the new valuation. -/

namespace SigmaChestnut
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}

lemma lower_level (h : x∈Base l) (p : x≠0) :
    level V x=0 := by
  have t := limit (l:=l) (little_le _ h) p
  have b := (mem_little.mp h)
  apply le_antisymm
  · by_contra! v
    obtain ⟨ε,a,g⟩ := exists_between v
    obtain ⟨i,f,e,k⟩ := ((t.eventually (lt_mem_nhds g)).and
      ((b ε a).and ((rate_top l).eventually (eventually_gt_atTop 0)))).exists
    exact f.not_ge ((div_le_iff₀ k).mpr ((high _).trans e))
  by_contra! v
  obtain ⟨ε,a,g⟩ := exists_between v
  obtain ⟨i,f,e,k,q⟩ := ((t.eventually (gt_mem_nhds a)).and
    ((b (-ε) (neg_pos.mpr g)).and (((rate_top l).eventually (eventually_gt_atTop 0)).and
      (away p)))).exists
  have j : den (x.rep i)≤-ε*rate V i := by rw [den_eq]; exact (SigmaDenominators.cost_le _).trans e
  apply f.not_ge
  exact (le_div_iff₀ k).mpr (by linarith only [low _ q,j])

lemma constant (h : x∈Base l) (p : x≠0) : value V x=1 := by
  apply NNReal.eq
  rw [eval _ p,lower_level (l:=l) h p,Real.exp_zero,NNReal.coe_one]

#print axioms lower_level
#print axioms constant
end
end SigmaChestnut

/-! A regular element of value at most one has negligible height. -/

namespace SigmaChestnut
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}

lemma detect (g : x∈small (rate_top l)) (r : x∈regular l) (v : value V x≤1) :
    x∈Base l := by
  by_cases p : x=0
  · rw [p]; exact zero_mem _
  rw [←NNReal.coe_le_coe,eval _ p,NNReal.coe_one,Real.exp_le_one_iff] at v
  have t := limit (l:=l) g p
  apply mem_little.mpr
  intro ε b
  have e : level V x<ε/2 := v.trans_lt (by positivity)
  filter_upwards [t.eventually (gt_mem_nhds e),mem_regular.mp r (ε/4) (by positivity),
    (rate_top l).eventually (eventually_gt_atTop 0),away p] with i h a k n
  have w := (div_lt_iff₀ k).mp (show index V x i<ε/2 from h)
  have c := SigmaGale.height_le n
  rw [den_eq] at c
  linarith only [w,c,a]

#print axioms detect
end
end SigmaChestnut

/-! The sampled argument grows at least as fast as the scale. -/

namespace SigmaChestnut
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}

lemma finite (s : Stock l a) : N u a∈small (rate_top l) :=
  SigmaDouble.nat_small (k:=6) l (s.range.mono fun _ p => p.le)

lemma nonzero (s : Stock l a) : N u a≠0 :=
  mk_ne_zero.mpr (s.pos.mono fun _ v => Nat.cast_ne_zero.mpr v.ne')

lemma argument (s : Stock l a) :
    Tendsto (fun i => log (a i)/rate V i) u (𝓝 (level V (N u a))) := by
  apply (limit (l:=l) (finite s) (nonzero s)).congr'
  have w : ∀ᶠ i in u,(N u a).rep i=(a i:ℚ) := eventually_rep_mk _ _
  filter_upwards [w] with i e
  rw [index,e,Rat.cast_natCast]

lemma grows (s : Stock l a) : 1< value V (N u a) := by
  rw [←NNReal.coe_lt_coe,NNReal.coe_one,eval _ (nonzero s),Real.one_lt_exp_iff]
  apply zero_lt_one.trans_le
  apply ge_of_tendsto (argument s)
  filter_upwards [s.bounds,(rate_top l).eventually (eventually_gt_atTop 0)] with i t h
  rw [one_le_div h]
  exact sub_nonneg.mp t.1

#print axioms finite
#print axioms nonzero
#print axioms argument
#print axioms grows
end
end SigmaChestnut

/-! The saving on denominators gives the strict lower bound on every nonzero differential. -/

namespace SigmaChestnut
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}

theorem test (s : Stock l a) (p : Priced V a x) (h : x∈small (rate_top l)) (d : x≠0) :
    1< value V x*value V (N u a) := by
  rw [←NNReal.coe_lt_coe,NNReal.coe_one,NNReal.coe_mul,eval _ d,eval _ (nonzero s),
    ←Real.exp_add,Real.one_lt_exp_iff]
  apply (show (0:ℝ)<1/2 by norm_num).trans_le
  apply ge_of_tendsto ((limit (l:=l) h d).add (argument s))
  filter_upwards [p (1/2) (by norm_num),(rate_top l).eventually (eventually_gt_atTop 0),away d]
    with i k v n
  unfold index
  rw [←add_div,le_div_iff₀ v]
  unfold toll at k
  linarith only [low _ n,k]

#print axioms test
end
end SigmaChestnut

/-! The eventual denominator cost is subadditive on sums and products. -/

namespace SigmaChestnut
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
open Finset
variable {C E : ℝ} {ι A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def Width (V : ℕ → ℕ) (C : ℝ) (x : U u) := ∀ᶠ i in u,den (x.rep i)≤ C*rate V i

lemma Width.add (p : Width V C x) (q : Width V E y) : Width V (C+E) (x+y) := by
  have e : ∀ᶠ i in u,x.rep i+y.rep i=(x+y).rep i := by
    apply mk_eq_iff.mp
    conv_rhs => rw [←mk_rep x,←mk_rep y,←map_add]
    rfl
  filter_upwards [p,q,e] with i a b k
  rw [←k,add_mul]
  exact (den_add ..).trans (add_le_add a b)

lemma Width.mul (p : Width V C x) (q : Width V E y) : Width V (C+E) (x*y) := by
  have e : ∀ᶠ i in u,x.rep i*y.rep i=(x*y).rep i := by
    apply mk_eq_iff.mp
    conv_rhs => rw [←mk_rep x,←mk_rep y,←map_mul]
    rfl
  filter_upwards [p,q,e] with i a b k
  rw [←k,add_mul]
  exact (den_mul ..).trans (add_le_add a b)

lemma Width.sum (f : ι → U u) (c : ι → ℝ) (h : ∀ j,Width V (c j) (f j))
    (s : Finset ι) : Width V (∑ j∈s,c j) (∑ j∈s,f j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    filter_upwards [SigmaWalnut.nat (u:=u) 0] with i g
    simp only [Nat.cast_zero] at g
    rw [←g,zero_mul]
    exact (Nat.cast_zero (R:=ℚ)) ▸ den_nat 0
  | @insert j s n ih =>
    rw [sum_insert n,sum_insert n]
    exact (h j).add ih

#print axioms Width
#print axioms Width.add
#print axioms Width.mul
#print axioms Width.sum
end
end SigmaChestnut

/-! A basis over the regular base gives a uniform bound on denominators. -/

namespace SigmaChestnut
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
open Finset
variable {C E : ℝ} {ι A B : Type} [CommRing A] [CommRing B] [Algebra A B]

lemma uniform [Fintype ι] (b : Module.Basis ι A B) (φ : B →+* U u)
    (e : ∀ t,φ (algebraMap A B t)∈regular l)
    (g : ∀ x,φ x∈small (rate_top l)) : ∃ C,∀ y,Width V C (φ y) := by
  choose c h using fun j => mem_bddHeight.mp (g (b j))
  have s (j : ι) : Width V (c j) (φ (b j)) := by
    filter_upwards [h j] with i a
    rw [den_eq]
    exact (SigmaDenominators.cost_le _).trans a
  have t (x : A) : Width V 1 (φ (algebraMap A B x)) := by
    filter_upwards [mem_regular.mp (e x) 1 zero_lt_one] with i f
    rwa [den_eq]
  refine ⟨∑ j,(1+c j),?_⟩
  intro y
  rw [←b.sum_repr y,map_sum]
  apply Width.sum
  intro j
  rw [Algebra.smul_def,map_mul]
  exact (t _).mul (s _)

#print axioms uniform
end
end SigmaChestnut

/-! A denominator bound valid for all powers forces the denominator of the element to be negligible. -/

namespace SigmaChestnut
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
open Finset
variable {C E : ℝ} {ι A B : Type} [CommRing A] [CommRing B] [Algebra A B]

lemma powers (l : Tendsto V u atTop) (h : ∀ n : ℕ,Width V C (x^n)) :
    x∈regular l := by
  rw [mem_regular]
  intro ε p
  obtain ⟨n,t⟩ := exists_nat_gt (C/ε)
  let k := n+1
  have a : C<(k:ℝ)*ε := by
    unfold k
    push_cast
    linarith only [(div_lt_iff₀ p).mp t,p]
  have e : ∀ᶠ i in u,x.rep i^k=(x^k).rep i := by
    apply mk_eq_iff.mp
    conv_rhs => rw [←mk_rep x,←map_pow]
    rfl
  filter_upwards [h k,e,(rate_top l).eventually (eventually_ge_atTop 0)] with i b w r
  rw [←w,den_eq,SigmaDenominators.cost,Rat.den_pow,Nat.cast_pow,Real.log_pow] at b
  apply le_of_mul_le_mul_left _ (show 0<(k:ℝ) by unfold k; positivity)
  rw [←mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_right a.le r)

#print axioms powers
end
end SigmaChestnut

/-! Bound every power in a fixed free basis to propagate regularity to the integral closure. -/

namespace SigmaChestnut
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
open Finset
variable {C E : ℝ} {ι A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem integral [Module.Free A B] [Module.Finite A B] (φ : B →+* U u)
    (e : ∀ t,φ (algebraMap A B t)∈regular l)
    (g : ∀ x,φ x∈small (rate_top l)) (b : B) : φ b∈regular l := by
  obtain ⟨C,h⟩ := uniform (l:=l) (Module.Free.chooseBasis A B) φ e g
  apply powers (C:=C) l
  intro n
  rw [←map_pow]
  exact h _

#print axioms integral
end
end SigmaChestnut
