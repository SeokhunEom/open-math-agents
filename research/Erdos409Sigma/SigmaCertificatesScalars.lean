import SigmaCertificatesFractions

/-! Numerators and denominators of moving constants still have bounded height. -/

namespace SigmaCertificates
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}

def numeral (t : ℕ → ℤ) := fun i => (MvPolynomial.C (t i):Param 2)

lemma val (t : ℕ → ℤ) : code u a q (numeral t)=integral u t := by
  apply congrArg (integral u)
  funext i
  exact MvPolynomial.eval_C _

lemma scalar (a q : ℕ → ℕ) (h : X∈constants l) : Ratio l a q X := by
  obtain ⟨m,p⟩ := SigmaTables.mem_constants.mp h
  let t := fun i => (X.rep i).num
  let v := fun i => ((X.rep i).den:ℤ)
  have k : integral u v=liftQ u (fun i => ((X.rep i).den:ℚ)) := by
    simp [v,integral_def]
  have e : X * integral u v=integral u t := by
    conv_lhs => lhs; rw [←mk_rep X]
    change liftQ u X.rep*integral u v=_
    rw [k,integral_def,←map_mul]
    apply congrArg (liftQ u)
    funext i
    change X.rep i*((X.rep i).den:ℚ)=((X.rep i).num:ℚ)
    rw [mul_comm,Rat.den_mul_eq_num]
  have s : integral u v∈small (rate_top l) := by
    rw [k]
    apply mk_mem_bddHeight.mpr
    obtain ⟨d,j⟩ := mem_bddHeight.mp m
    refine ⟨d,?_⟩
    filter_upwards [j] with i hi
    rw [log_nat (X.rep i).den_nz]
    have r := SigmaSharp.den_le_height (X.rep i)
    rw [SigmaExcess.den_eq] at r
    exact r.trans hi
  have r := mem_lookup.mp p
  refine ⟨numeral t,numeral v,
    ⟨r.map (fun x => MvPolynomial.C x.num),?_⟩,
    ⟨r.map (fun x => MvPolynomial.C (x.den:ℤ)),?_⟩,?_,?_⟩
  · rw [val,←e]
    exact mul_mem m s
  · rwa [val]
  · rw [val,k]
    exact mk_ne_zero.mpr (.of_forall fun _ => Nat.cast_ne_zero.mpr (Rat.den_nz _))
  rw [val,val,e]

#print axioms val
#print axioms scalar
end
end SigmaCertificates
