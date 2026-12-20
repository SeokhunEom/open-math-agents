import SigmaFourthCharts

/-! Use the fourth-power image at each divisor of the output base. -/

namespace SigmaFourth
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
open SigmaDouble
open ArithmeticJacobian SigmaSum

variable {n M a q b r w k K : ℕ} {x y z : ℚ} {v : FinPlace ℚ}
variable {F I A : Type} [Field F] [Fintype I] [Fintype A]

lemma Valid.finite_pick (h : Valid M a q w b r x y z) (v : FinPlace ℚ) :
    ∃ t,0 ≤ log (v.abv (M*(r:ℚ)*jaclog (M:ℚ) a q w b r x y z t)) -
      penalty v.place (row (a:ℚ) q w b r x y t) := by
  have p (t) : M*(r:ℚ)*jaclog (M:ℚ) a q w b r x y z t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr h.pm.ne')
      (Nat.cast_ne_zero.mpr h.pr.ne')) (h.jne t)
  by_cases u : v.abv (r:ℚ)=1
  · by_cases c : v.abv (M:ℚ)=1
    · have e : v.abv ((M*r:ℕ):ℚ)=1 := by rw [Nat.cast_mul,map_mul,c,u,one_mul]
      refine ⟨.raw,pair_fee ?_ h.pq (p .raw) (SigmaExcess.initial v h.pa e)⟩
      simp only [jaclog,row,factor,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
        Nat.cast_mul]
      ring
    refine ⟨.shift,pair_fee ?_ h.pq (p .shift) (SigmaExcess.initial v h.pw u)⟩
    simp only [jaclog,row,factor,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    have mp : (M:ℚ)≠0 := Nat.cast_ne_zero.mpr h.pm.ne'
    rw [←mul_div_assoc,show M*(r:ℚ)*(1/M)=r by field_simp]
    ring
  have sp : 0< M*geom q := Nat.mul_pos h.pm (by unfold geom; omega)
  refine ⟨.image,pair_fee ?_ h.pq (p .image)
    (SigmaExcess.square v h.pr h.pb sp (h.mr.symm.mul_right h.ph) u)⟩
  simp only [jaclog,row,factor,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,geom]
  push_cast
  ring

#print axioms Valid.finite_pick
end
end SigmaFourth
