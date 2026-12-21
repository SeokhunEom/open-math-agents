import Mathlib
import OAI.NumberTheory.Vojta.Geometry.Ultrafield.BoundedHeight
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.FieldTower
import OAI.NumberTheory.Vojta.Unbounded.RelativeJacobian
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws

import OAI.NumberTheory.Vojta.Unbounded.Transfer.MarkedPrimes
import OAI.NumberTheory.Transcendence.Fields.Disjoint

/-! Tools for the application of the relative Jacobian inequality to integral pairs.
Extracted from SigmaVojtaAll, SigmaUltralogAll and SigmaUltralogAffineAll.
OpenAI Math revision 0a7d702ba75db81ba09de7600adeefcd637588c1. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open Real (log)

abbrev U (u : Ultrafilter ℕ) := Ultrafield u (fun _ => ℚ)

abbrev liftQ (u : Ultrafilter ℕ) : (ℕ → ℚ) →+* U u := Ultrafield.mk

abbrev small {u : Ultrafilter ℕ} {L : ℕ → ℝ} (hl : Tendsto L u atTop) : Subfield (U u) :=
  bddHeight hl
lemma eval_quot {K : Type} [Field K] {u : Ultrafilter ℕ}
    (φ : K →+* U u) :
    ArithmeticJacobian.IsEval u (fun z => (φ z).rep) where
  zero := mk_eq_zero.mp (by rw [mk_rep, map_zero])
  one := (mk_eq_mk (y := 1)).mp (by rw [mk_rep, map_one, map_one])
  add x y := (mk_eq_mk (y := (φ x).rep + (φ y).rep)).mp (by simp)
  mul x y := (mk_eq_mk (y := (φ x).rep * (φ y).rep)).mp (by simp)
lemma cheap_Q {u : Ultrafilter ℕ} {H : ℕ → ℝ} (lim : Tendsto H u atTop) :
    NegligibleFieldCost u H (fun _ => ℚ) :=
  ⟨fun _ => 1,fun _ => one_pos,fun C => lim.eventually (eventually_ge_atTop (C 1 * cost 1 ℚ))⟩

def ord (v : FinPlace ℚ) (x : ℤ) := -log (v.abv (x:ℚ))

namespace ord
variable (v : FinPlace ℚ)

lemma unit_bound (x : ℤ) : v.abv (x:ℚ) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v.abv)
    (fun _ => by simp) v.isNonarchimedean

lemma nonneg (x : ℤ) : 0 ≤ ord v x :=
  neg_nonneg.mpr (Real.log_nonpos (apply_nonneg _ _) (unit_bound v x))

lemma pos {x : ℤ} (hx : x≠0) : 0 < v.abv (x:ℚ) :=
  v.abv.pos (by exact_mod_cast hx)

lemma nonunit {x : ℤ} (hx : x≠0) (h : v.abv (x:ℚ) ≠ 1) :
    step v.place ≤ ord v x := by
  have lt := lt_of_le_of_ne (unit_bound v x) h
  have ge : v.step ≤ v.abv ((x:ℚ)⁻¹) := by
    apply le_of_not_gt
    rw [v.abv_lt_step_iff,map_inv₀,inv_le_one₀ (pos v hx)]
    exact lt.not_ge
  rw [step_eq_log,ord,←Real.log_inv,←map_inv₀]
  exact Real.log_le_log v.step_pos ge

end ord

open Gauge

lemma inf_log (v : NumberField.InfinitePlace ℚ) (x : ℤ) :
    log ((Place.inf v).abv (x : ℚ)) = log (x:ℝ) := by
  change log (v (x:ℚ))=_
  rw [v.map_intCast,Int.norm_eq_abs,Real.log_abs]

#print axioms eval_quot
#print axioms cheap_Q
#print axioms inf_log
end
end SigmaVojta

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)


variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {K : Type} [Field K] {I : Type} {d : ℕ} {X : ℕ → ℕ}

def fee (x : ℚ) (v : Place ℚ) : ℝ := penalty v (fun _ : Unit => x)
def cost (x : ℚ) : ℝ := mean (fee x)

lemma fee_nn (x : ℚ) (v : Place ℚ) : 0 ≤ fee x v := penalty_nonneg ..

lemma fee_eq {x : ℚ} {v : Place ℚ} (hx : v.abv x ≠ 1) : fee x v = step v :=
  penalty_of_nonunit (fun h => hx (h ()))

lemma fee_zero {x : ℚ} {v : Place ℚ} (hx : v.abv x = 1) : fee x v = 0 :=
  penalty_of_unit (fun _ => hx)

lemma fee_mean {x : ℚ} (hx : x ≠ 0) : HasMean (fee x) (cost x) :=
  ⟨finiteSupport_penalty (f:=fun _ _ : Unit => x) (fun _ _ => hx) (fun _ => ()),rfl⟩
structure Model (H : ℕ → ℝ) (φ : K →+* U u) : Prop where
  lim : Tendsto H u atTop
  ht : ∀ z, φ z ∈ small lim

lemma log_nat {z : ℕ} (hz : z ≠ 0) : height (z:ℚ)=Real.log z := by
  have h : (1:ℝ) ≤ z := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
  rw [←Int.cast_natCast,height_intCast,Int.norm_eq_abs,Int.cast_natCast,abs_of_nonneg
    (Nat.cast_nonneg z),max_eq_right h]
open UniqueFactorizationMonoid (radical)

def rad (y : ℕ) : ℕ := radical y

lemma unit_dvd (v : FinPlace ℚ) {x y : ℕ} (h : x ∣ y) (hy : v.abv (y:ℚ) = 1) :
    v.abv (x:ℚ)=1 := by
  have hn (a : ℕ) : v.abv (a:ℚ) ≤ 1 := by simpa using ord.unit_bound v a
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul,map_mul] at hy
  exact le_antisymm (hn x) (hy.symm.le.trans (mul_le_of_le_one_right (apply_nonneg ..) (hn k)))

lemma fee_fin (v : FinPlace ℚ) {y : ℕ} (hy : 0< y) :
    fee y v.place ≤ ord v (rad y) := by
  by_cases h : v.abv (rad y:ℚ) = 1
  · have u := unit_dvd v (show y ∣ (rad y)^y from Nat.dvd_radical_pow_self hy.ne') (by rw [Nat.cast_pow,map_pow,h,one_pow])
    rw [fee_zero (v:=v.place) (x:=(y:ℚ)) u]
    exact ord.nonneg ..
  exact (penalty_le ..).trans (ord.nonunit v (by exact_mod_cast (Nat.radical_pos y).ne')
    (by simpa only [Int.cast_natCast] using h))

lemma cost_rad {y : ℕ} (hy : 0< y) : cost (y:ℚ) ≤ log (rad y:ℝ) := by
  have hm := (hasMean_arch (P:=Place ℚ) (log (rad y:ℝ))).sub
    (hasMean_log (P:=Place ℚ) (rad y:ℚ))
  rw [sub_zero] at hm
  apply (fee_mean (by exact_mod_cast hy.ne')).le hm
  intro v
  cases v with
  | inf v =>
    change fee (y:ℚ) (.inf v) ≤ arch (Place.inf v) (log (rad y:ℝ)) -
      log ((Place.inf v).abv (rad y:ℚ))
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),
      ← Int.cast_natCast (R:=ℚ) (rad y),inf_log,Int.cast_natCast,sub_self]
    exact penalty_le ..
  | fin v =>
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro he; cases he)),zero_sub]
    have h := fee_fin v hy
    rw [ord,Int.cast_natCast] at h
    exact h
open IntermediateField Set in
theorem makeModel {A : Type} [Finite A] (hh : Tendsto H u atTop) (y : U u) (c : A → U u)
    (yh : y ∈ small hh) (ch : ∀ a, c a ∈ small hh) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra.EssFiniteType ℚ K)
      (φ : K →+* U u) (z : K) (a : A → K),
      φ z=y ∧ (∀ i, φ (a i)=c i) ∧ Model H φ ∧
      adjoin ℚ (insert z (range a)) = ⊤ := by
  let s := insert y (range c)
  let K := adjoin ℚ s
  have fg : Algebra.EssFiniteType ℚ K :=
    essFiniteType_iff.mpr (fg_adjoin_of_finite ((Set.finite_range c).insert y))
  have h : K.toSubfield ≤ small hh := by
    apply adjoin_le_subfield
    · rintro _ ⟨q,rfl⟩
      exact SubfieldClass.ratCast_mem _ q
    rintro _ (rfl|⟨i,rfl⟩)
    · exact yh
    exact ch _
  let z : K := ⟨y,subset_adjoin ℚ s (mem_insert ..)⟩
  let a (i : A) : K := ⟨c i,subset_adjoin ℚ s (mem_insert_of_mem _ (mem_range_self _))⟩
  refine ⟨K,inferInstance,inferInstance,fg,K.val.toRingHom,z,a,rfl,fun _ => rfl,
    ⟨hh,fun w => h w.property⟩,?_⟩
  suffices t : letI : Algebra ℚ K := K.algebra'; adjoin ℚ (insert z (range a)) = ⊤ from t
  apply lift_injective K
  rw [IntermediateField.lift_top,lift_adjoin,Set.image_insert_eq,←Set.range_comp]
  rfl

def N (u : Ultrafilter ℕ) (y : ℕ → ℕ) : U u := liftQ u (fun i => (y i:ℚ))

lemma N_ne {y : ℕ → ℕ} (u : Ultrafilter ℕ) (h : ∀ i, 0 < y i) : N u y ≠ 0 :=
  mk_ne_zero.mpr (.of_forall fun i => by exact_mod_cast (h i).ne')
lemma log_le_nat {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : log (x:ℝ) ≤ log (y:ℝ) :=
  Real.log_le_log (by positivity) (by exact_mod_cast h)

lemma baseline (v : FinPlace ℚ) (P : I → ℚ) (g : v.abv (d:ℚ)=1 → ∀ j, v.abv (P j)=1) :
    penalty v.place P ≤ fee (d:ℚ) v.place := by
  by_cases h : v.abv (d:ℚ)=1
  · rw [penalty_of_unit (g h)]
    exact fee_nn ..
  rw [fee_eq (v:=v.place) (x:=(d:ℚ)) h]
  exact penalty_le ..
lemma bounded_input (hl : Tendsto H u atTop) (hp : ∀ i, 0< X i)
    (h : ∀ i, log (X i:ℝ)≤ H i) : N u X ∈ small hl := by
  apply mk_mem_bddHeight.mpr
  refine ⟨1,.of_forall fun i => ?_⟩
  rw [log_nat (hp i).ne',one_mul]
  exact h i

#print axioms cost_rad
#print axioms makeModel
#print axioms baseline
#print axioms bounded_input
end
end SigmaUltralog
