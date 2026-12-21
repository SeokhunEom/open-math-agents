import SigmaLarkPaper
import SigmaChestnutPaper

/-! Comparison between a finite place and infinity with arbitrary bounded-height coefficients. -/

/-! A finite spanning family gives one denominator bound for all powers of an integral element. -/

namespace SigmaOriole
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

lemma uniform [Module.Finite A B] (φ : B →+* U u)
    (e : ∀ t,φ (algebraMap A B t) ∈ regular l)
    (g : ∀ x,φ x ∈ small (rate_top l)) : ∃ C,∀ y,Width V C (φ y) := by
  obtain ⟨n,b,m⟩ := Module.Finite.exists_fin (R:=A) (M:=B)
  choose c h using fun j => mem_bddHeight.mp (g (b j))
  have s (j : Fin n) : Width V (c j) (φ (b j)) := by
    filter_upwards [h j] with i a
    rw [den_eq]
    exact (SigmaDenominators.cost_le _).trans a
  have t (x : A) : Width V 1 (φ (algebraMap A B x)) := by
    filter_upwards [mem_regular.mp (e x) 1 zero_lt_one] with i f
    rwa [den_eq]
  refine ⟨∑ j,(1+c j),?_⟩
  intro y
  obtain ⟨d,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp
    (show y ∈ Submodule.span A (Set.range b) by rw [m];trivial)
  rw [map_sum]
  apply Width.sum
  intro j
  rw [Algebra.smul_def,map_mul]
  exact (t _).mul (s _)

lemma integral (φ : B →+* U u) (e : ∀ t,φ (algebraMap A B t) ∈ regular l)
    (g : ∀ x,φ x ∈ small (rate_top l)) {y : B} (w : IsIntegral A y) :
    φ y ∈ regular l := by
  let T := Algebra.adjoin A ({y} : Set B)
  let _ : Module.Finite A T := Algebra.finite_adjoin_simple_of_isIntegral w
  let ψ : T →+* U u := φ.comp T.val.toRingHom
  obtain ⟨C,m⟩ := uniform (A:=A) (l:=l) ψ (fun t => e t) (fun x => g x.val)
  apply SigmaChestnut.powers (C:=C) l
  intro n
  let a : T := ⟨y,Algebra.subset_adjoin (Set.mem_singleton y)⟩
  change Width V C (ψ a ^ n)
  rw [←map_pow]
  exact m _

#print axioms uniform
#print axioms integral
end
end SigmaOriole

/-! Negligible denominators define an integrally closed ring stable under the sparse coordinates. -/

namespace SigmaOriole
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}

def ringOf (l : Tendsto V u atTop) (φ : K →+* U u) : Subring K :=
  (regular l).toSubring.comap φ

lemma whole_iff {z : U u} : z ∈ regular l ↔ Whole u (rate V) z := by
  rw [mem_regular,Whole,SigmaDenominators.cheap]
  simp only [den_eq]

lemma stable [Algebra.EssFiniteType ℚ K] (M : Model (rate V) φ) :
    StableRing M (ringOf l φ) := by
  constructor
  · intro y h
    exact (whole_iff (l:=l)).mpr (whole_little M.lim (M.mem_L.mp h))
  · intro I _ b B i x h
    exact (whole_iff (l:=l)).mpr (coord M B i (whole_iff.mp (show φ x ∈ regular l from h)))

lemma adjoined (M : Model (rate V) φ) (s : S ⊆ (ringOf l φ : Set K))
    (h : x ∈ Algebra.adjoin ℚ S) : x ∈ ringOf l φ := by
  induction h using Algebra.adjoin_induction with
  | mem x hx => exact s hx
  | algebraMap r =>
    exact (whole_iff (l:=l)).mpr (whole_little M.lim (M.mem_L.mp (M.L.algebraMap_mem r)))
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

lemma closed (M : Model (rate V) φ) (s : S ⊆ (ringOf l φ : Set K))
    (h : IsIntegral (Algebra.adjoin ℚ S) x) : x ∈ ringOf l φ := by
  change φ x ∈ regular l
  refine integral (A:=Algebra.adjoin ℚ S) (l:=l) φ ?_ M.ht h
  intro y
  change y.val ∈ ringOf l φ
  exact adjoined (x:=y.val) M s y.property

#print axioms whole_iff
#print axioms stable
#print axioms adjoined
#print axioms closed
end
end SigmaOriole

/-! The real growth valuation contracts sparse logarithmic coordinates and detects regular units. -/

namespace SigmaOriole
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}

def arch (l : Tendsto V u atTop) (M : Model (rate V) φ) : Valuation K ℝ≥0 :=
  SigmaChestnut.valuation (l:=l) φ M.ht

omit [CharZero K] in
lemma soft (M : Model (rate V) φ) (h : Soft u (rate V) (φ x)) : arch l M x ≤ 1 := by
  by_cases n : x=0
  · simp [n]
  have p := (map_ne_zero φ).mpr n
  change value V (φ x) ≤ 1
  rw [←NNReal.coe_le_coe,SigmaChestnut.eval V p,NNReal.coe_one,Real.exp_le_one_iff]
  by_contra! k
  obtain ⟨ε,a,g⟩ := exists_between k
  have d := SigmaChestnut.limit (l:=l) (M.ht x) p
  obtain ⟨i,f,e,r⟩ := ((d.eventually (lt_mem_nhds g)).and
    ((h ε a).and ((rate_top l).eventually (eventually_gt_atTop 0)))).exists
  exact f.not_ge ((div_le_iff₀ r).mpr ((le_max_right ..).trans e))

lemma real_mild [Algebra.EssFiniteType ℚ K] (M : Model (rate V) φ) :
    Mild M (arch l M) := by
  constructor
  · intro x hx n
    exact SigmaChestnut.constant (l:=l) (M.mem_L.mp hx) ((map_ne_zero φ).mpr n)
  · intro I _ b B i x
    by_cases n : x=0
    · simp [n]
    rw [part_apply,factor _ _ n,map_mul]
    exact mul_le_of_le_one_right zero_le (soft M (soft_weight M B i n))

omit [CharZero K] in
lemma positive (M : Model (rate V) φ) (h : x ∈ ringOf l φ) (n : x ≠ 0) :
    1 ≤ arch l M x := by
  refine le_of_not_gt fun e => ?_
  have g := SigmaChestnut.detect (l:=l) (M.ht x) h e.le
  exact e.ne (SigmaChestnut.constant (l:=l) g ((map_ne_zero φ).mpr n))

#print axioms soft
#print axioms real_mild
#print axioms positive
end
end SigmaOriole

/-! A single rational place contributes at most the total nonnegative mean. -/

namespace SigmaOriole
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
variable {p : FinPlace ℚ} {I : Type} {z y : U u}

lemma single {E : Place ℚ → ℝ} {m : ℝ} (h : HasMean E m)
    (g : ∀ v,0 ≤ E v) (v : Place ℚ) : E v ≤ m := by
  rw [←h.2]
  have b := le_hasSum h.1.hasSum v (fun w _ => mul_nonneg w.weight_pos.le (g w))
  rw [Place.rat_weight,one_mul] at b
  exact b

lemma absolute (p : FinPlace ℚ) (q : ℚ) : |log (p.abv q)| ≤ 2*height q :=
  single (log_mean q) (fun _ => abs_nonneg _) (.fin p)

lemma upper (p : FinPlace ℚ) (q : ℚ) : log (p.abv q) ≤ den q :=
  (le_max_right ..).trans (single (den_mean q) (ld_nn q) (.fin p))

def loc (p : FinPlace ℚ) (V : ℕ → ℕ) (z : U u) (i : ℕ) :=
  log (p.abv (z.rep i))/rate V i

def order (p : FinPlace ℚ) (V : ℕ → ℕ) (z : U u) :=
  limUnder (u:Filter ℕ) (loc p V z)

lemma limit (p : FinPlace ℚ) (h : z ∈ small (rate_top l)) :
    Tendsto (loc p V z) u (𝓝 (order p V z)) := by
  obtain ⟨C,b⟩ := mem_bddHeight.mp h
  have k : ∀ᶠ i in u,loc p V z i ∈ Set.Icc (-(2*C)) (2*C) := by
    filter_upwards [b,(rate_top l).eventually (eventually_gt_atTop 0)] with i e t
    apply abs_le.mp
    rw [loc,abs_div,abs_of_pos t]
    exact (div_le_iff₀ t).mpr ((absolute p _).trans (by linarith only [e]))
  obtain ⟨c,_,a⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map (loc p V z))
    (show Set.Icc (-(2*C)) (2*C) ∈ u.map (loc p V z) from Ultrafilter.mem_coe.mp k)
  rw [Ultrafilter.coe_map] at a
  exact tendsto_nhds_limUnder ⟨c,a⟩

#print axioms single
#print axioms absolute
#print axioms upper
#print axioms limit
end
end SigmaOriole

/-! The normalized logarithm at a fixed finite place obeys the valuation laws. -/

namespace SigmaOriole
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
variable {p : FinPlace ℚ} {I : Type} {z y : U u}

lemma product (p : FinPlace ℚ) (g : z ∈ small (rate_top l)) (h : y ∈ small (rate_top l))
    (a : z ≠ 0) (b : y ≠ 0) : order p V (z*y) = order p V z + order p V y := by
  have e : ∀ᶠ i in u,z.rep i*y.rep i=(z*y).rep i := by
    apply mk_eq_iff.mp
    conv_rhs => rw [←mk_rep z,←mk_rep y,←map_mul]
    rfl
  apply tendsto_nhds_unique (limit p (l:=l) (mul_mem g h))
  apply ((limit p (l:=l) g).add (limit p (l:=l) h)).congr'
  filter_upwards [e,ne_rep a,ne_rep b] with i w a b
  unfold loc
  rw [←w,map_mul,Real.log_mul (p.abv.pos a).ne' (p.abv.pos b).ne',add_div]

lemma maximum (p : FinPlace ℚ) (g : z ∈ small (rate_top l)) (h : y ∈ small (rate_top l))
    (r : z+y ≠ 0) :
    order p V (z+y) ≤ max (order p V z) (order p V y) := by
  have e : ∀ᶠ i in u,z.rep i+y.rep i=(z+y).rep i := by
    apply mk_eq_iff.mp
    conv_rhs => rw [←mk_rep z,←mk_rep y,←map_add]
    rfl
  apply le_of_tendsto_of_tendsto (limit p (l:=l) (add_mem g h))
    ((limit p (l:=l) g).max (limit p (l:=l) h))
  filter_upwards [e,ne_rep r,(rate_top l).eventually (eventually_gt_atTop 0)] with i k n t
  rw [←k] at n
  unfold loc
  rw [←k,max_div_div_right t.le]
  apply div_le_div_of_nonneg_right _ t.le
  rcases le_total (p.abv (z.rep i)) (p.abv (y.rep i)) with d|d
  · exact (Real.log_le_log (p.abv.pos n) ((p.isNonarchimedean _ _).trans
      (max_eq_right d).le)).trans (le_max_right ..)
  exact (Real.log_le_log (p.abv.pos n) ((p.isNonarchimedean _ _).trans
    (max_eq_left d).le)).trans (le_max_left ..)

#print axioms product
#print axioms maximum
end
end SigmaOriole

/-! The finite-place growth valuation on a bounded-height model. -/

namespace SigmaOriole
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
variable {p : FinPlace ℚ} {I : Type} {z y : U u}

def norm (p : FinPlace ℚ) (V : ℕ → ℕ) (z : U u) : ℝ≥0 :=
  if z=0 then 0 else ⟨exp (order p V z),Real.exp_nonneg _⟩

lemma eval (p : FinPlace ℚ) (V : ℕ → ℕ) (h : z ≠ 0) :
    (norm p V z : ℝ) = exp (order p V z) := by
  simp [norm,h]
  rfl

@[simp] lemma zero (p : FinPlace ℚ) (V : ℕ → ℕ) : norm p V (0 : U u)=0 := by simp [norm]

lemma one (p : FinPlace ℚ) (l : Tendsto V u atTop) : norm p V (1 : U u)=1 := by
  have g : (1 : U u) ∈ small (rate_top l) := one_mem _
  have d := product p (l:=l) g g one_ne_zero one_ne_zero
  rw [one_mul] at d
  apply NNReal.eq
  rw [eval _ _ one_ne_zero,show order p V (1:U u)=0 by linarith,Real.exp_zero,NNReal.coe_one]

lemma mul (p : FinPlace ℚ) (g : z ∈ small (rate_top l)) (h : y ∈ small (rate_top l)) :
    norm p V (z*y) = norm p V z*norm p V y := by
  by_cases a : z=0
  · simp [a]
  by_cases b : y=0
  · simp [b]
  apply NNReal.eq
  rw [NNReal.coe_mul,eval _ _ a,eval _ _ b,eval _ _ (mul_ne_zero a b),
    product p (l:=l) g h a b,Real.exp_add]

lemma add (p : FinPlace ℚ) (g : z ∈ small (rate_top l)) (h : y ∈ small (rate_top l)) :
    norm p V (z+y) ≤ max (norm p V z) (norm p V y) := by
  by_cases a : z=0
  · simp [a]
  by_cases b : y=0
  · simp [b]
  by_cases r : z+y=0
  · simp [r]
  rw [le_max_iff,←NNReal.coe_le_coe,←NNReal.coe_le_coe,eval _ _ r,eval _ _ a,eval _ _ b,
    Real.exp_le_exp,Real.exp_le_exp,←le_max_iff]
  exact maximum p (l:=l) g h r

def padic (p : FinPlace ℚ) (l : Tendsto V u atTop) (M : Model (rate V) φ) :
    Valuation K ℝ≥0 where
  toFun := fun x => norm p V (φ x)
  map_zero' := by rw [map_zero,zero]
  map_one' := by rw [map_one,one p l]
  map_mul' := by
    intro a b
    rw [map_mul]
    exact mul p (l:=l) (M.ht a) (M.ht b)
  map_add_le_max' := by
    intro a b
    rw [map_add]
    exact add p (l:=l) (M.ht a) (M.ht b)

#print axioms eval
#print axioms zero
#print axioms one
#print axioms mul
#print axioms add
#print axioms padic
end
end SigmaOriole

/-! A nonpositive local exponent for whole elements and triviality on negligible-height scalars. -/

namespace SigmaOriole
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
variable {p : FinPlace ℚ} {I : Type} {z y : U u}

def upperSize (C : ℝ) : ℝ≥0 := ⟨exp C,Real.exp_nonneg _⟩

lemma unit_size : upperSize 0=1 := NNReal.eq Real.exp_zero

lemma bound {C : ℝ} (s : z ∈ small (rate_top l))
    (h : Tiny u (rate V) (fun i => log (p.abv (z.rep i))-C*rate V i)) :
    norm p V z ≤ upperSize C := by
  by_cases n : z=0
  · rw [n,zero];exact zero_le
  rw [←NNReal.coe_le_coe,eval _ _ n]
  change exp _ ≤ exp C
  rw [Real.exp_le_exp]
  by_contra! k
  obtain ⟨a,b,g⟩ := exists_between k
  obtain ⟨i,f,e,r⟩ := (((limit p (l:=l) s).eventually (lt_mem_nhds g)).and
    ((h (a-C) (sub_pos.mpr b)).and ((rate_top l).eventually (eventually_gt_atTop 0)))).exists
  exact f.not_ge ((div_le_iff₀ r).mpr (by linarith only [e]))

lemma whole (p : FinPlace ℚ) (M : Model (rate V) φ) (g : x ∈ ringOf l φ) :
    padic p l M x ≤ 1 := by
  rw [← unit_size]
  refine bound (p:=p) (l:=l) (M.ht x) ?_
  have h := whole_iff.mp (show φ x ∈ regular l from g)
  exact Tiny.mono h (.of_forall fun i => by rw [zero_mul,sub_zero];exact upper p _)

lemma trivial (p : FinPlace ℚ) (M : Model (rate V) φ) :
    Flat (padic p l M) M.L.toSubfield := by
  have k (y : K) (hy : y ∈ M.L) : padic p l M y ≤ 1 :=
    whole p M (x:=y) ((whole_iff (l:=l)).mpr (whole_little M.lim (M.mem_L.mp hy)))
  intro x hx n
  have f := mul_le_of_le_one_right (zero_le (a:=padic p l M x)) (k _ (inv_mem hx))
  rw [←map_mul,mul_inv_cancel₀ n,map_one] at f
  exact le_antisymm (k _ hx) f

#print axioms unit_size
#print axioms bound
#print axioms whole
#print axioms trivial
end
end SigmaOriole

/-! A single selected logarithmic coordinate costs at most one prime step plus the basis cost. -/

namespace SigmaOriole
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
variable {p : FinPlace ℚ} {I : Type} {z y : U u}

lemma select [Fintype I] [DecidableEq I] {q r : ℚ}
    (a : I → ℚ) (j : I) (F : Option Unit → I → ℚ) (J : Option Unit → ℚ)
    (hf : ∀ k i,F k i=points q a (fun _ : Unit => j) k i)
    (hj : ∀ k,J k=dets (fun _ : Unit => r) k) (v : Place ℚ) :
    ∃ k,max 0 (log (v.abv r)-step v) ≤
      log (v.abv (J k))-penalty v (F k) + ∑ i, fee (a i) v := by
  rcases le_total (log (v.abv r)-step v) 0 with h|h
  · refine ⟨none,?_⟩
    have f : F none=a := funext fun i => hf none i
    have w := fee_le_sum 1 a a (fun _ => Or.inr rfl) v
    rw [fee_zero (by rw [map_one]),zero_add] at w
    rw [max_eq_left h,f,hj,show dets (fun _ : Unit => r) none = 1 from rfl,map_one,Real.log_one]
    linarith
  refine ⟨some (),?_⟩
  rw [max_eq_right h,hj,show dets (fun _ : Unit => r) (some ())=r from rfl]
  exact (sub_le_sub_left (penalty_le v _) _).trans
    (le_add_of_nonneg_right (sum_nonneg fun i _ => fee_nn _ _))

lemma charge_bound [Fintype I] [DecidableEq I] {q r : ℚ} (hq : q ≠ 0)
    (a : I → ℚ) (ha : ∀ i,a i ≠ 0) (j : I) (F : Option Unit → I → ℚ) (J : Option Unit → ℚ)
    (hf : ∀ k i,F k i=points q a (fun _ : Unit => j) k i)
    (hj : ∀ k,J k=dets (fun _ : Unit => r) k)
    {L : ℝ} (h : ∀ sel : Place ℚ → Option Unit, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (J (sel v))) - penalty v (F (sel v))) ≤ L) (v : Place ℚ) :
    log (v.abv r)-step v ≤ L + ∑ i,cost (a i) := by
  choose sel hs using select (q:=q) (r:=r) a j F J hf hj
  have hn (k i) : F k i ≠ 0 := by
    rw [hf]
    rcases point_mem q a (fun _ : Unit => j) k i with e|e
    · exact e.symm ▸ hq
    exact e.symm ▸ ha i
  have hm : HasMean (fun v : Place ℚ => log (v.abv (J (sel v))) - penalty v (F (sel v)))
      (∑ᶠ v : Place ℚ, v.weight * (log (v.abv (J (sel v))) - penalty v (F (sel v)))) :=
    ⟨(finiteSupport_log J sel).sub (finiteSupport_penalty hn sel),rfl⟩
  have s := hasMean_sum (s:=Finset.univ) (f:=fun i => fee (a i))
    (m:=fun i => cost (a i)) (fun i _ => fee_mean (ha i))
  exact ((le_max_right ..).trans (hs v)).trans
    ((single (hm.add s) (fun t => (le_max_left ..).trans (hs t)) v).trans
      (add_le_add (h sel) le_rfl))

#print axioms select
#print axioms charge_bound
end
end SigmaOriole

/-! Bound the logarithmic derivative at one finite place, allowing a nonsparse basis. -/

namespace SigmaOriole
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
variable {p : FinPlace ℚ} {I : Type} {z y : U u}
open KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
variable {b : Basis I K Ω[K⁄ℚ]} {a : I → K} [Fintype I] [DecidableEq I]
variable [Algebra.EssFiniteType ℚ K]

theorem jacobian (p : FinPlace ℚ) (M : Model (rate V) φ)
    (ha : ∀ i,a i ≠ 0) (hb : ∀ i,dlog ℚ (a i)=b i)
    {r : K} (hx : x ≠ 0) (i : I) (hr : r=b.repr (dlog ℚ x) i) (nz : r ≠ 0) :
    Tiny u (rate V) (fun n => log (p.abv ((φ r).rep n)) - ∑ j,cost ((φ (a j)).rep n)) := by
  let j := fun _ : Unit => i
  let R := fun _ : Unit => r
  let f := points x a j
  have hf (k l) : f k l≠0 := by
    unfold f
    rcases point_mem x a j k l with h|h
    · exact h.symm ▸ hx
    exact h.symm ▸ ha l
  have hn : ∀ k, dets R k≠0 := by
    rintro (_|k)
    · exact one_ne_zero
    exact nz
  have ht := fun z => mem_bddHeight.mp (M.ht z)
  have hd : ∃ l : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ l := ⟨_,fun _ => le_rfl⟩
  have pos (y : K) (h : y≠0) : ∀ᶠ n in u, (φ y).rep n≠0 :=
    mk_ne_zero.mp (by rw [mk_rep]; exact (map_ne_zero φ).mpr h)
  have an : ∀ᶠ n in u, ∀ l, (φ (a l)).rep n≠0 :=
    eventually_all.mpr fun l => pos _ (ha l)
  have cnt := Tiny.const M.lim (charge ℚ ℚ+step (Place.fin p))
  intro ε he
  have he' : 0<ε/2 := by positivity
  have bound := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd M.lim (cheap_Q M.lim) ht b f hf (dets R)
    (jac_points x a j b hb R (fun _ => hr)) hn he'
  filter_upwards [an,pos x hx,(eval_quot φ).one,bound,cnt _ he']
    with n nc nx no nb nt
  have eF (k l) : (φ (f k l)).rep n =
      points ((φ x).rep n) (fun t => (φ (a t)).rep n) j k l := by
    cases k with
    | none => rfl
    | some k => by_cases h : l=j k <;> simp [f,points,h]
  have eJ (k) : (φ (dets R k)).rep n=dets (fun _ : Unit => (φ r).rep n) k := by
    cases k with
    | none => exact no
    | some => rfl
  have z := charge_bound nx _ nc i _ _ eF eJ nb (.fin p)
  rw [Place.abv_fin] at z
  linarith only [z,nt]

#print axioms jacobian
end
end SigmaOriole

/-! Control the valuation of a coordinate by a constant depending only on the logarithmic basis. -/

namespace SigmaOriole
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
variable {p : FinPlace ℚ} {I : Type} {z y : U u}
open KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
variable {b : Basis I K Ω[K⁄ℚ]} {a : I → K} [Fintype I] [DecidableEq I]
variable [Algebra.EssFiniteType ℚ K]

lemma coordinate (p : FinPlace ℚ) (M : Model (rate V) φ)
    (ha : ∀ i,a i ≠ 0) (hb : ∀ i,dlog ℚ (a i)=b i)
    {C : ℝ} (d : Tiny u (rate V) (fun n => (∑ j,cost ((φ (a j)).rep n))-C*rate V n))
    (j : I) (x : K) : padic p l M (part b j x) ≤ upperSize C * padic p l M x := by
  by_cases hx : x=0
  · simp [hx]
  rw [part_apply,factor _ _ hx,map_mul,mul_comm]
  refine mul_le_mul' ?_ le_rfl
  by_cases n : weight b j x=0
  · rw [n,map_zero];exact zero_le
  have w := jacobian p M ha hb hx j (r:=weight b j x) rfl n
  refine bound (l:=l) (p:=p) (M.ht (weight b j x)) ?_
  exact (w.add d).mono (.of_forall fun _ => (sub_add_sub_cancel ..).ge)

theorem mild (p : FinPlace ℚ) (M : Model (rate V) φ) : Mild M (padic p l M) := by
  refine ⟨trivial p M,?_⟩
  intro J _ b B
  obtain ⟨g,h,s,t⟩ := B.data
  have d := Tiny.sum M.lim univ (fun i n => cost ((φ (g i)).rep n)) (fun i _ => s i)
  intro i x
  simpa only [unit_size,one_mul] using
    (coordinate (l:=l) (C:=0) p M h t (by simpa only [zero_mul,sub_zero] using d) i x)

omit [DecidableEq I] [Algebra.EssFiniteType ℚ K] [CharZero K] in
lemma budget (M : Model (rate V) φ) (ha : ∀ i,a i ≠ 0) :
    ∃ C : ℝ,Tiny u (rate V) (fun n => (∑ j,cost ((φ (a j)).rep n))-C*rate V n) := by
  choose g hg using fun i => mem_bddHeight.mp (M.ht (a i))
  have h : ∀ᶠ n in u, ∀ i, height ((φ (a i)).rep n) ≤ g i*rate V n :=
    eventually_all.mpr hg
  have e : ∀ᶠ n in u, ∀ i, (φ (a i)).rep n ≠ 0 :=
    eventually_all.mpr (fun i => ne_rep ((map_ne_zero φ).mpr (ha i)))
  refine ⟨∑ j,2*g j,(Tiny.const M.lim 0).mono ?_⟩
  filter_upwards [h,e] with n f k
  rw [sub_nonpos,sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_assoc]
  exact (show cost ((φ (a i)).rep n) ≤ 2*height ((φ (a i)).rep n)
    from by simpa only [pow_one] using cost_pow (k i) 1).trans
    (mul_le_mul_of_nonneg_left (f i) (by norm_num))

#print axioms coordinate
#print axioms mild
#print axioms budget
end
end SigmaOriole

/-! Every rational derivation on the bounded-height model is bounded at a fixed finite place. -/

namespace SigmaOriole
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian
open Real (log exp)
variable {p : FinPlace ℚ} {I : Type} {z y : U u}
open KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
variable {b : Basis I K Ω[K⁄ℚ]} {a : I → K} [Fintype I] [DecidableEq I]
variable [Algebra.EssFiniteType ℚ K]

omit [DecidableEq I] [Algebra.EssFiniteType ℚ K] in
lemma linear (b : Basis I K Ω[K⁄ℚ]) (P : Derivation ℚ K K)
    {B : ℝ≥0} (g : ∀ i x,v (part b i x) ≤ B*v x) :
    ∃ R : ℝ≥0,∀ x,v (P x) ≤ R*v x := by
  let L := P.liftKaehlerDifferential
  refine ⟨(∑ i,v (L (b i)))*B,?_⟩
  intro x
  have k : ∑ i,L (b i)*part b i x=P x := by
    rw [← P.liftKaehlerDifferential_comp_D,← b.sum_repr (D ℚ K x),map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  rw [←k,mul_assoc]
  refine v.map_sum_le fun i _ => ?_
  rw [map_mul]
  exact mul_le_mul' (single_le_sum (f:=fun i => v (L (b i))) (fun _ _ => zero_le)
    (mem_univ i)) (g i x)

theorem bounded (p : FinPlace ℚ) (l : Tendsto V u atTop) (M : Model (rate V) φ)
    (P : Derivation ℚ K K) : ∃ R : ℝ≥0,∀ x,padic p l M (P x) ≤ R*padic p l M x := by
  obtain ⟨J,_,a,b,_,h,_⟩ := marked (Set.empty_subset (Set.univ : Set K)) (dSpan_univ ℚ)
  have n (i : J) : a i ≠ 0 := by
    intro e
    apply b.ne_zero i
    rw [←h,e,dlog,inv_zero,zero_smul]
  obtain ⟨C,d⟩ := budget M n
  exact linear b P (coordinate (l:=l) p M n h d)

#print axioms linear
#print axioms bounded
end
end SigmaOriole

/-! Pull the coefficient problem into the finite subfield generated by the algebraic tuple. -/

namespace SigmaOriole
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}

abbrev pull (E : IntermediateField ℚ K) (S : Set K) := E.val ⁻¹' S

lemma algebraic (s : S ⊆ (E : Set K)) (e : E ≤ (adjoin ℚ S).acl) (y : E) :
    IsAlgebraic (adjoin ℚ (pull E S)) y := by
  have h : E.val '' pull E S = S := by
    apply Set.image_preimage_eq_of_subset
    exact fun z hz => ⟨⟨z,s hz⟩,rfl⟩
  rw [←mem_acl,←map_mem_acl E.val,adjoin_map,h]
  exact e y.property

omit [CharZero K] in
lemma restrict_test {B : Type} [Field B] {v' : Valuation B ℝ≥0} (f : B →+* K)
    (h : ∀ x,v' x = v (f x)) {b : I → B} {z : ℕ → B}
    (a : ∀ i,f (b i)=c i) (e : ∀ n,f (z n)=Z n) :
    Test v' z j b ↔ Test v Z j c := by
  simp only [Test,Vanish,sums,h,map_sum,map_mul,a,e]

lemma pool_pull (E : IntermediateField ℚ K)
    {y : E} (h : (y:K) ∈ Pool (rate V) φ) :
    y ∈ Pool (rate V) (φ.comp E.val.toRingHom) :=
  ⟨fun k => h.1 (congrArg Subtype.val k),h.2⟩

lemma which (S : Set K) (c : I → K)
    (a : ∀ i,IsAlgebraic (adjoin ℚ S) (c i)) :
    adjoin ℚ (S ∪ Set.range c) ≤ (adjoin ℚ S).acl := by
  apply adjoin_le_iff.mpr
  rintro y (h|⟨i,rfl⟩)
  · exact (adjoin ℚ S).le_acl (subset_adjoin _ _ h)
  exact mem_acl.mpr (a i)

#print axioms algebraic
#print axioms restrict_test
#print axioms pool_pull
#print axioms which
end
end SigmaOriole

/-! Finite-place vanishing implies real vanishing for an algebraic coefficient tuple. -/

namespace SigmaOriole
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}

set_option maxHeartbeats 500000 in
theorem descend_algebraic [Finite I] (M : Model (rate V) φ)
    (f : S.Finite) (hs : S ⊆ Pool (rate V) φ) (r : S ⊆ (ringOf l φ : Set K))
    (st : t ∈ S) (ht : t ∈ M.L) (tr : Transcendental ℚ t)
    (z : ∀ n, Z n ∈ adjoin ℚ S) (q : ∀ n,Z n ∈ Pool (rate V) φ)
    (g : Vanish (arch l M) Z) (a : ∀ i,IsAlgebraic (adjoin ℚ S) (c i))
    (h : Test (padic p l M) Z j c) : Test (arch l M) Z j c := by
  let E := adjoin ℚ (S ∪ Set.range c)
  let _ : Algebra.EssFiniteType ℚ E :=
    essFiniteType_iff.mpr (fg_adjoin_of_finite (f.union (Set.finite_range c)))
  have u : S ⊆ (E : Set K) := Set.subset_union_left.trans (subset_adjoin _ _)
  have w : adjoin ℚ S ≤ E := adjoin_le_iff.mpr u
  let b : I → E := fun i => ⟨c i,subset_adjoin _ _ (Or.inr ⟨i,rfl⟩)⟩
  let d : ℕ → E := fun n => ⟨Z n,w (z n)⟩
  let t' : E := ⟨t,u st⟩
  let ψ := φ.comp E.val.toRingHom
  have N : Model (rate V) ψ := ⟨M.lim,fun y => M.ht y.val⟩
  have e : pull E S ⊆ (ringOf l ψ : Set E) := fun _ hy => r hy
  have k : Transcendental ℚ t' := fun m => tr (m.algHom E.val)
  have l₁ : Test (padic p l N) d j b ↔ Test (padic p l M) Z j c :=
    restrict_test E.val.toRingHom (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have l₂ : Test (arch l N) d j b ↔ Test (arch l M) Z j c :=
    restrict_test E.val.toRingHom (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  apply l₂.mp
  exact horizontal N (real_mild N) (mild p N) (stable N) (t:=t') ht k
    (S:=pull E S) (fun _ hy => pool_pull E (hs hy)) (algebraic u (which S c a))
    (fun _ => adjoined N e) (fun _ => closed N e) (fun _ => positive N)
    (fun n => pool_pull E (q n)) g (l₁.mpr h)

#print axioms descend_algebraic
end
end SigmaOriole

/-! Compare real and finite vanishing even when the coefficients are transcendental over the slopes. -/

namespace SigmaOriole
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}

open OAI.NumberTheory.Transcendence.FieldDerivation

theorem compare [Finite I] [Algebra.EssFiniteType ℚ K] (M : Model (rate V) φ)
    (f : S.Finite) (hs : S ⊆ Pool (rate V) φ) (r : S ⊆ (ringOf l φ : Set K))
    (st : t ∈ S) (ht : t ∈ M.L) (tr : Transcendental ℚ t)
    (z : ∀ n, Z n ∈ adjoin ℚ S) (q : ∀ n,Z n ∈ Pool (rate V) φ)
    (g : Vanish (arch l M) Z)
    (h : Test (padic p l M) Z j c) : Test (arch l M) Z j c := by
  let _ := Fintype.ofFinite I
  let E := adjoin ℚ S
  refine descend (fun x => IsAlgebraic E x) ?_
    (fun b => descend_algebraic M f hs r st ht tr z q g) univ (fun i _ => mem_univ i) h
  intro x hx
  obtain ⟨P,a⟩ := not_forall.mp fun u => hx (isAlgebraic_iff_deriv_zero.mpr u)
  exact ⟨P.restrictScalars ℚ,a,fun i => P.map_algebraMap ⟨Z i,z i⟩,bounded p l M _⟩

#print axioms compare
end
end SigmaOriole
