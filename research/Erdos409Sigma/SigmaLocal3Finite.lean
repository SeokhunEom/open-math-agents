import SigmaLocal3Fees
import SigmaLocal3Nonzero

/-! At primes of the third base use its square as a coordinate. -/

namespace SigmaLocal3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
open SigmaThreeMin (phi)
open SigmaVolume3 (Good Profit view coeff logs)
variable {n M a q b r c z t w : ℕ} {x : Fin 3 → ℚ} {y : ℚ} {v : FinPlace ℚ}


variable (h : Valid M a q t w b r c z x y)
include h


set_option maxHeartbeats 600000 in
lemma Valid.finite (v : FinPlace ℚ) :
    ∃ m,0≤log (v.abv ((M:ℚ)*norm r z*density M a q t w b r c z x y m)) -
      penalty v.place (row a q t w b c z x m) := by
  have R : (r:ℚ)≠0 := Nat.cast_ne_zero.mpr h.pr.ne'
  have Q : 0<phi q := by simp [phi]
  have P := h.pm
  by_cases j : v.abv (z:ℚ)=1
  · by_cases k : v.abv (r:ℚ)=1
    · have u : v.abv (norm r z:ℚ)=1 := by
        rw [norm,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,k,j,one_pow,one_mul]
      by_cases d : v.abv (M:ℚ)=1
      · have e : v.abv ((M*norm r z:ℕ):ℚ)=1 := by rw [Nat.cast_mul,map_mul,d,u,one_mul]
        refine ⟨some .base,triple_fee ?_ h.pq h.pt (h.ne _) (SigmaExcess.initial v h.pa e)⟩
        simp only [density,logs,coeff,slope,row,view,stage,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,Nat.cast_mul]
        ring
      refine ⟨none,triple_fee ?_ h.pq h.pt (h.ne _) (SigmaExcess.initial v h.pw u)⟩
      simp only [density,logs,coeff,row,view,input,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
      rw [←mul_div_assoc,show M*(norm r z:ℚ)*(1/M)=(norm r z:ℚ) by field_simp]
      ring
    have e : v.abv ((M*phi q*z:ℕ):ℚ)=1 := by
      rw [Nat.cast_mul,map_mul,j,mul_one]
      exact unit v h.pr (Nat.mul_pos P Q) (h.rm.mul_right h.rq) k
    refine ⟨some .middle,triple_fee ?_ h.pq h.pt (h.ne _) (SigmaExcess.initial v h.pb e)⟩
    simp only [density,logs,coeff,slope,row,view,stage,norm,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,Nat.cast_mul,
      Nat.cast_pow]
    rw [←mul_div_assoc,show M*((r:ℚ)^2*z)*((phi q:ℚ)/r^2)=M*(phi q:ℚ)*z by field_simp]
    ring
  have U : 0<phi r := by simp [phi]
  refine ⟨some .last,triple_fee ?_ h.pq h.pt (h.ne _)
    (SigmaExcess.square v h.pz h.pc (Nat.mul_pos (Nat.mul_pos P Q) U)
      ((h.zm.mul_right h.zq).mul_right h.zr) j)⟩
  simp only [density,logs,coeff,slope,row,view,stage,norm,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,Nat.cast_mul,Nat.cast_pow]
  rw [←mul_div_assoc,show M*((r:ℚ)^2*z)*((phi q:ℚ)*phi r/r^2)=M*(phi q:ℚ)*phi r*z by field_simp]
  ring

#print axioms Valid.finite
end
end SigmaLocal3
