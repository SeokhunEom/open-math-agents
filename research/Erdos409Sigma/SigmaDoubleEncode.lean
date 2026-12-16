import SigmaDoubleExclusion

/-! Represent a bounded-height rational parameter by three polynomially bounded natural coordinates. -/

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
open SigmaUltralog (Z)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {x : U u}
variable {A : Type} {s : ℕ → A → ℕ}

def part (x : ℚ) : Fin 3 → ℕ :=
  ![x.num.toNat,(-x.num).toNat,x.den]

lemma part_small (h : x ∈ small (rate_top l)) (j : Fin 3) :
    variableAt u (fun n => part (x.rep n) j) ∈ small (rate_top l) := by
  obtain ⟨C,b⟩ := mem_bddHeight.mp h
  apply mk_mem_bddHeight.mpr
  refine ⟨C,?_⟩
  filter_upwards [b] with n hn
  apply le_trans _ hn
  let v := x.rep n
  change height (part v j:ℚ) ≤ height v
  rw [height_log,height_log,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
  apply log_le_nat (by omega)
  apply max_le _ ((Rat.den_pos v).trans_le (le_max_right ..))
  have d : part v j ≤ max v.num.natAbs v.den := by
    unfold part
    fin_cases j
    · exact le_trans (show v.num.toNat ≤ v.num.natAbs by omega) (le_max_left ..)
    · exact le_trans (show (-v.num).toNat ≤ v.num.natAbs by omega) (le_max_left ..)
    exact le_max_right ..
  exact d

lemma recover (x : U u) (h : ∀ j,variableAt u (fun n => part (x.rep n) j) ∈ Hull (Z u s)) :
    x ∈ Hull (Z u s) := by
  have e : x=(variableAt u (fun n => part (x.rep n) 0)-
      variableAt u (fun n => part (x.rep n) 1))/variableAt u (fun n => part (x.rep n) 2) := by
    unfold variableAt liftQ
    rw [←map_sub,←mk_div]
    conv_lhs => rw [←mk_rep x]
    apply mk_eq_mk.mpr
    filter_upwards with n
    let v := x.rep n
    change v=((v.num.toNat:ℚ)-((-v.num).toNat:ℚ))/(v.den:ℚ)
    rw [show (v.num.toNat:ℚ)-((-v.num).toNat:ℚ)=v.num by
      exact_mod_cast (show ((v.num.toNat:ℤ)-((-v.num).toNat:ℤ))=v.num by omega)]
    exact (Rat.num_div_den _).symm
  rw [e]
  exact div_mem (sub_mem (h 0) (h 1)) (h 2)

#print axioms part_small
#print axioms recover
end
end SigmaDouble
