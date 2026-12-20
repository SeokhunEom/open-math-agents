import SigmaCargoDependence

/-! At unequal local sizes, the leading prime compensates for a nonunit root. -/

namespace SigmaIncline
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaVolumeModel
open SigmaTri (cl prior)
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {a q r : ℕ} {s : ℚ}

def earn (s : ℚ) (v : Place ℚ) := max (log (v.abv s)) 0

lemma earn_mean (s : ℚ) : HasMean (earn s) (height s) := by
  have h := OAI.NumberTheory.ABC.hasMean_height_div s 1
  simp only [div_one,map_one] at h
  refine (congrArg (HasMean · (height s)) (funext fun v => ?_)).mp h
  unfold earn
  rcases le_total (v.abv s) 1 with hx | hx
  · rw [max_eq_right hx,Real.log_one,max_eq_right (Real.log_nonpos (v.abv.nonneg _) hx)]
  rw [max_eq_left hx,max_eq_left (Real.log_nonneg hx)]

lemma earn_log (s : ℚ) (v : Place ℚ) : earn s v=log (max 1 (v.abv s)) := by
  unfold earn
  rcases le_total (v.abv s) 1 with hx | hx
  · rw [max_eq_left hx,Real.log_one,max_eq_right (Real.log_nonpos (v.abv.nonneg _) hx)]
  rw [max_eq_right hx,max_eq_left (Real.log_nonneg hx)]

lemma extra (v : FinPlace ℚ) (unit : v.abv (2:ℚ)=1) (ne : v.abv s ≠ 1) :
    v.abv (-2*(1+s)) = max 1 (v.abv s) := by
  have e : v.abv (1:ℚ)≠v.abv s := by rw [map_one];exact ne.symm
  rw [map_mul,map_neg_eq_map,unit,one_mul,
    v.isNonarchimedean.add_eq_max_of_ne (map_neg_eq_map _) e,map_one]

structure Split (q r a : ℕ) : Prop where
  pos : 0< a
  pq : q.Prime
  pr : r.Prime
  qr : q≠r
  qa : q.Coprime a
  ra : r.Coprime a
  oddq : 2< q
  oddr : 2< r

lemma units {v : FinPlace ℚ} (p : q.Prime) (h : 2< q) (n : v.abv (q:ℚ)≠1)
    (u : 0< a) (z : q.Coprime a) : v.abv (a:ℚ)=1 ∧ v.abv (2:ℚ)=1 := by
  have o := ord_strict (by exact_mod_cast p.pos.ne' : (q:ℤ)≠0)
    (by rw [Int.cast_natCast];exact n : v.abv (((q:ℤ):ℚ))≠1)
  have t := p.coprime_iff_not_dvd.mpr (show ¬q∣2 from fun e => h.not_ge
    (Nat.le_of_dvd (by decide) e))
  exact ⟨unit_nat o u z,by simpa using unit_nat o (by decide) t⟩

#print axioms earn_mean
#print axioms earn_log
#print axioms extra
#print axioms units
end
end SigmaIncline
