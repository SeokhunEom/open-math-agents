import SigmaTallTransfer
import SigmaFourthStep

/-! Two independent gains. Switch the input coordinate at the next prime and retain the square-step chart in the new base direction. -/

namespace SigmaBridge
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
open ArithmeticJacobian
open SigmaSaving (Axis join rat multipliers balance shared large_unit swap_root profit columns
  root_dual prime_dual front blocks slopes_det diag roots)
open SigmaTall (Chart point factor Cell)
open SigmaUltralog (Z N)
variable {A I K : Type} [Field K] {v : FinPlace ℚ}
variable {M Q X g q a y b : ℕ}

abbrev width := 8

def pick (X a q : K) (t : Bool) := if t then a*q^2 else X
def cost (X g a q : K) (t : Bool) := if t then g/(a*q^2) else 1/X

lemma select (p : 0< X) (h : 0< g) (c : q.Coprime g)
    (t : 0< a) (d : 0< q) (j : q.Coprime Q) (e : v.abv (Q:ℚ)=1) :
    ∃ i,fee (pick (X:ℚ) a q i) v.place ≤ log (v.abv ((q*Q:ℚ)*cost (X:ℚ) g a q i)) := by
  by_cases r : v.abv (q:ℚ)=1
  · refine ⟨false,?_⟩
    simp only [pick,cost,Bool.false_eq_true,↓reduceIte,←mul_div_assoc,mul_one]
    have w : v.abv ((q*Q:ℕ):ℚ)=1 := by rw [Nat.cast_mul,map_mul,r,e,one_mul]
    simpa only [Nat.cast_mul,SigmaExcess.income,sub_nonneg,Place.abv_fin] using
      SigmaExcess.initial v p w
  refine ⟨true,?_⟩
  have u : 0< Q := Nat.pos_of_ne_zero (fun z => by simp [z] at e)
  have s := SigmaExcess.square v d t (Nat.mul_pos u h) (j.mul_right c) r
  simp only [SigmaExcess.income,sub_nonneg,Place.abv_fin,Nat.cast_mul] at s
  simpa only [pick,cost,↓reduceIte,mul_assoc,mul_div_assoc] using s

#print axioms select
end
end SigmaBridge
