import SigmaLookupAll

/-! Measure the rational denominator on the logarithmic scale, separately from the total height. -/

namespace SigmaDenominators
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup
open Real (log)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} {l : Tendsto N u atTop}
variable {x y : U u} {v : ℕ → ℚ}

def cost (x : ℚ) := log x.den

lemma cost_pos (x : ℚ) : 0≤ cost x :=
  Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr x.den_nz)

lemma cost_le (x : ℚ) : cost x≤ height x := by
  rw [height_log,cost]
  exact Real.log_le_log (by exact_mod_cast x.den_pos) (by exact_mod_cast le_max_right ..)

lemma cost_dvd {x y z : ℚ} (h : z.den ∣ x.den*y.den) : cost z≤ cost x+cost y := by
  have p := x.den_pos
  have q := y.den_pos
  rw [cost,cost,cost,←Real.log_mul (by positivity) (by positivity),←Nat.cast_mul]
  exact Real.log_le_log (by exact_mod_cast z.den_pos) (by exact_mod_cast Nat.le_of_dvd (by positivity) h)

def cheap (u : Ultrafilter ℕ) (N : ℕ → ℕ) (x : U u) :=
  Tiny u (rate N) (fun i => cost (x.rep i))

def fits (u : Ultrafilter ℕ) (N : ℕ → ℕ) (x : U u) :=
  Tiny u (rate N) (fun i => height (x.rep i) - rate N i)

lemma cheap_mk : cheap u N (liftQ u v) ↔ Tiny u (rate N) (fun i => cost (v i)) := by
  unfold cheap Tiny
  exact forall_congr' fun _ => forall_congr' fun _ =>
    eventually_congr ((eventually_rep_mk u v).mono fun _ h => by simp only [liftQ,h])

lemma fits_mk : fits u N (liftQ u v) ↔
    Tiny u (rate N) (fun i => height (v i)-rate N i) := by
  unfold fits Tiny
  exact forall_congr' fun _ => forall_congr' fun _ =>
    eventually_congr ((eventually_rep_mk u v).mono fun _ h => by simp only [liftQ,h])

#print axioms cost_pos
#print axioms cost_le
#print axioms cost_dvd
#print axioms cheap_mk
#print axioms fits_mk
end
end SigmaDenominators

/-! Rationals with subpower denominator form an algebra over the negligible-height field. -/

namespace SigmaDenominators
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup
open Real (log)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} {l : Tendsto N u atTop}
variable {x y : U u} {v : ℕ → ℚ}

def regular (l : Tendsto N u atTop) : Subalgebra (Base l) (U u) where
  carrier := {x | cheap u N x}
  algebraMap_mem' := fun x => (mem_little.mp x.property).mono (.of_forall fun i => cost_le _)
  mul_mem' := by
    intro a b ha hb
    change cheap u N (a*b)
    rw [←mk_rep a,←mk_rep b,←map_mul]
    exact cheap_mk.mpr ((Tiny.add ha hb).mono (.of_forall fun i => cost_dvd (Rat.mul_den_dvd ..)))
  add_mem' := by
    intro a b ha hb
    change cheap u N (a+b)
    rw [←mk_rep a,←mk_rep b,←map_add]
    exact cheap_mk.mpr ((Tiny.add ha hb).mono (.of_forall fun i => cost_dvd (Rat.add_den_dvd ..)))

lemma mem_regular : x∈regular l ↔ cheap u N x := Iff.rfl

lemma int_mem (l : Tendsto N u atTop) (z : ℕ → ℤ) :
    liftQ u (fun i => (z i:ℚ))∈regular l := by
  rw [mem_regular,cheap_mk]
  simpa only [cost,Rat.den_intCast,Nat.cast_one,Real.log_one] using Tiny.const (rate_top l) 0

lemma nat_mem (l : Tendsto N u atTop) (z : ℕ → ℕ) :
    liftQ u (fun i => (z i:ℚ))∈regular l := by
  simpa only [Int.cast_natCast] using int_mem l (fun i => (z i:ℤ))

#print axioms regular
#print axioms mem_regular
#print axioms int_mem
#print axioms nat_mem
end
end SigmaDenominators

/-! An integer at least as large as the scale is nonzero, and its inverse has a large denominator. -/

namespace SigmaDenominators
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup
open Real (log)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} {l : Tendsto N u atTop}
variable {x y : U u} {v : ℕ → ℚ}

lemma large {x : ℕ → ℕ} (l : Tendsto N u atTop) (h : ∀ᶠ i in u, N i≤ x i) :
    liftQ u (fun i => (x i:ℚ))≠0 ∧ (liftQ u (fun i => (x i:ℚ)))⁻¹ ∉ regular l := by
  have a := l.eventually (eventually_gt_atTop 0)
  constructor
  · apply mk_ne_zero.mpr
    filter_upwards [h,a] with i hi hp
    exact_mod_cast (lt_of_lt_of_le hp hi).ne'
  rw [mem_regular,liftQ,←mk_inv]
  intro t
  have y := cheap_mk.mp t (1/2) (by norm_num)
  obtain ⟨i,hx,hl,hp,hy⟩ := (h.and ((a).and (((rate_top l).eventually
    (eventually_gt_atTop 0)).and y))).exists
  have xp := hl.trans_le hx
  change cost ((x i:ℚ)⁻¹)≤1/2 * rate N i at hy
  rw [cost,Rat.inv_natCast_den_of_pos xp] at hy
  have v : rate N i≤ log (x i) :=
    Real.log_le_log (by exact_mod_cast hl) (by exact_mod_cast hx)
  linarith

lemma nat_fits {x : ℕ → ℕ} (l : Tendsto N u atTop) (z : ∀ᶠ i in u, 0< x i)
    {c : ℝ} (p : 0< c) (h : ∀ᶠ i in u, (x i:ℝ)≤ c*(N i:ℝ)) :
    fits u N (liftQ u (fun i => (x i:ℚ))) := by
  apply fits_mk.mpr
  apply (Tiny.const (rate_top l) (log c)).mono
  filter_upwards [z,h,l.eventually (eventually_gt_atTop 0)] with i zi hi ni
  rw [log_nat zi.ne',rate,sub_le_iff_le_add,← Real.log_mul p.ne' (by positivity)]
  exact Real.log_le_log (by positivity) hi

#print axioms large
#print axioms nat_fits
end
end SigmaDenominators

/-! A common denominator for any finite family of regular elements has negligible height. -/

namespace SigmaDenominators
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup
open Real (log)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} {l : Tendsto N u atTop}
variable {x y : U u} {v : ℕ → ℚ}

def product [Fintype I] (x : I → U u) (i : ℕ) := ∏ t,((x t).rep i).den

lemma product_pos [Fintype I] (x : I → U u) (i : ℕ) : 0< product x i :=
  prod_pos (fun _ _ => Rat.den_pos _)

lemma product_small [Fintype I] (l : Tendsto N u atTop)
    (x : I → U u) (h : ∀ t,x t∈regular l) :
    Tiny u (rate N) (fun i => height (product x i:ℚ)) := by
  apply (Tiny.sum (rate_top l) univ (fun t i => cost ((x t).rep i))
    (fun t _ => mem_regular.mp (h t))).mono
  refine .of_forall fun i => ?_
  rw [log_nat (product_pos x i).ne',product,Nat.cast_prod,
    Real.log_prod (fun t _ => by exact_mod_cast ((x t).rep i).den_nz)]
  exact le_rfl

lemma scaled [Fintype I] (x : I → U u) (i : ℕ) (t : I) :
    ∃ y : ℤ, (product x i:ℚ)*(x t).rep i=(y:ℚ) := by
  have h : ((x t).rep i).den ∣ product x i :=
    dvd_prod_of_mem (fun j => ((x j).rep i).den) (mem_univ t)
  obtain ⟨w,e⟩ := h
  refine ⟨((x t).rep i).num*(w:ℤ),?_⟩
  rw [e,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,←Rat.den_mul_eq_num]
  ring

#print axioms product_pos
#print axioms product_small
#print axioms scaled
end
end SigmaDenominators

/-! Simultaneous clearing of denominators gives a box of side N squared without a factor depending on the length of the tuple. -/

namespace SigmaDenominators
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup
open Real (log)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} {l : Tendsto N u atTop}
variable {x y : U u} {v : ℕ → ℚ}

lemma int_box {n : ℕ} (hn : 0< n) {z : ℤ} (h : height (z:ℚ)≤2*log n) :
    |z|≤((n^2:ℕ):ℤ) := by
  rw [height_intCast,Int.norm_eq_abs] at h
  have a : (1:ℝ)≤ max 1 |(z:ℝ)| := le_max_left ..
  have k : log (max 1 |(z:ℝ)|) ≤ log ((n:ℝ)^2) := by
    rw [Real.log_pow,Nat.cast_ofNat]
    exact h
  have y := (Real.log_le_log_iff (zero_lt_one.trans_le a) (by positivity)).mp k
  exact_mod_cast (le_max_right _ _).trans y

theorem integral [Fintype I] (l : Tendsto N u atTop)
    (x : I → U u) (h : ∀ t,x t∈regular l) (b : ∀ t,fits u N (x t)) :
    IntegralList N 2 x := by
  choose y e using scaled x
  let p : ℕ → ℚ := fun i => (product x i:ℚ)
  refine ⟨liftQ u p,y,?_,?_,?_⟩
  · exact mk_ne_zero.mpr (.of_forall fun i => by
      unfold p
      exact_mod_cast (product_pos x i).ne')
  · intro t
    rw [←mk_rep (x t),←map_mul]
    exact congrArg (liftQ u) (funext fun i => e i t)
  have a (t : I) := Tiny.add (product_small l x h) (show
      Tiny u (rate N) (fun i => height ((x t).rep i)-rate N i) from b t)
  filter_upwards [eventually_all.mpr (fun t => a t 1 zero_lt_one),
      l.eventually (eventually_gt_atTop 0)] with i hi pn
  intro t
  apply int_box pn
  rw [←e i t]
  apply (height_mul_le ..).trans
  have m := hi t
  unfold rate at m
  linarith

#print axioms int_box
#print axioms integral
end
end SigmaDenominators

/-! A finite algebraic presentation over the rationals suffices to give a finite space of regular elements of at most unit normalized height. -/

namespace SigmaDenominators
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup
open Real (log)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} {l : Tendsto N u atTop}
variable {x y : U u} {v : ℕ → ℚ}

open KaehlerDifferential

theorem span {T : Type} {z : T → U u} {k : ℕ} (a : Generic l k z)
    (S : Set (U u)) (F : Set (U u)) (f : F.Finite)
    (d : ∀ x∈S, IsAlgebraic (IntermediateField.adjoin ℚ F) x)
    (h : ∀ x∈S, IsAlgebraic (IntermediateField.adjoin (Base l) (Set.range z)) x)
    (r : ∀ x∈S,x∈regular l) (b : ∀ x∈S,fits u N x) :
    FiniteDimensional (Base l) (Submodule.span (Base l) S) := by
  have : FiniteDimensional (U u) (dSpan ℚ F) :=
    Module.Finite.span_of_finite _ (f.image _)
  refine finite_span (W := dSpan ℚ F) a (by decide : 0<2) S
    (fun x hx => mem_dSpan.mpr (IntermediateField.mem_acl.mpr (d x hx))) h ?_
  intro I _ x e
  exact integral l x (fun i => r _ (e i)) (fun i => b _ (e i))

#print axioms span
end
end SigmaDenominators
