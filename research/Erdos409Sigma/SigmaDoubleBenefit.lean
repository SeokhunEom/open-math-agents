import SigmaDoubleFinite

/-! Each row earns the test contribution less the archimedean loss, accounting for the product formula. -/

namespace SigmaDouble
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open ArithmeticJacobian SigmaSum
open SigmaThreeMin (Step phi)
variable {n M a q b r w k K : ℕ} {x y z : ℚ} {v : FinPlace ℚ}
variable {F I A : Type} [Field F] [Fintype I] [Fintype A]

def benefit (M a q r : ℕ) (x y z : ℚ) (v : Place ℚ) :=
  earn ![x,y] (M*z) v - arch v (loss M a q r) - log (v.abv (M*(r:ℚ)))

lemma benefit_mean : HasMean (benefit M a q r x y z) (reward M a q r x y z) := by
  have e := ((earn_mean ![x,y] (M*z)).sub (hasMean_arch (loss M a q r))).sub
    (hasMean_log (M*(r:ℚ)))
  rw [sub_zero] at e
  exact e

variable (h : Valid M a q w b r x y z)
include h

lemma Valid.infinite (v : NumberField.InfinitePlace ℚ) :
    -loss M a q r ≤ log ((Place.inf v).abv
      (M*(r:ℚ)*jaclog (M:ℚ) a q w b r x y z .raw)) -
      penalty (.inf v) (row (a:ℚ) q w b r x y .raw) := by
  have e : penalty (.inf v) (row (a:ℚ) q w b r x y .raw)=0 :=
    le_antisymm (penalty_le ..) (penalty_nonneg ..)
  have pm := h.pm
  have pr := h.pr
  have pa := h.pa
  have pq := h.pq
  rw [e,sub_zero,real_log]
  simp only [jaclog,factor,row,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_one]
  rw [←mul_div_assoc,mul_one,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  unfold loss
  linarith only [le_max_right (0:ℝ) (log a+log q-log M-log r)]

lemma Valid.pick (v : Place ℚ) :
    ∃ t,benefit M a q r x y z v ≤ log (v.abv (jaclog (M:ℚ) a q w b r x y z t)) -
      penalty v (row (a:ℚ) q w b r x y t) := by
  have n : M*(r:ℚ)≠0 := mul_ne_zero (Nat.cast_ne_zero.mpr h.pm.ne')
    (Nat.cast_ne_zero.mpr h.pr.ne')
  suffices ∃ t,earn ![x,y] (M*z) v - arch v (loss M a q r) ≤
      log (v.abv (M*(r:ℚ)*jaclog (M:ℚ) a q w b r x y z t)) -
        penalty v (row (a:ℚ) q w b r x y t) by
    obtain ⟨t,s⟩ := this
    rw [map_mul,Real.log_mul (v.abv.pos n).ne' (v.abv.pos (h.jne t)).ne'] at s
    refine ⟨t,?_⟩
    unfold benefit
    linarith only [s]
  rcases lt_or_ge 0 (earn ![x,y] (M*z) v) with p|p
  · have g : 0 ≤ arch v (loss M a q r) := by
      cases v with
      | inf v => rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl))];exact le_max_left ..
      | fin v => rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro k; cases k))]
    refine ⟨.probe,(sub_le_self _ g).trans (test (h.rne .probe) (mul_ne_zero n (h.jne .probe))
      ?_ v p)⟩
    rw [←h.normal,factor]
    have r' : (r:ℚ)≠0 := Nat.cast_ne_zero.mpr h.pr.ne'
    field_simp
  cases v with
  | inf v =>
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl))]
    exact ⟨.raw,by linarith only [p,h.infinite v]⟩
  | fin v =>
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro k; cases k)),sub_zero]
    obtain ⟨t,b⟩ := h.finite_pick v
    exact ⟨t,p.trans b⟩

#print axioms benefit_mean
#print axioms Valid.infinite
#print axioms Valid.pick
end
end SigmaDouble
