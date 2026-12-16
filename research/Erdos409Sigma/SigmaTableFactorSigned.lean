import SigmaTableFactorConstant

/-! Recover any rational family from unsigned numerators and denominators up to a fixed sign. -/

namespace SigmaTableFactor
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
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}

lemma signed (u : Ultrafilter ℕ) (x : U u) :
    let m := variableAt u (fun i => (x.rep i).num.natAbs)
    let d := variableAt u (fun i => (x.rep i).den)
    x=m/d ∨ x= -(m/d) := by
  intro m d
  let y := fun i => ((x.rep i).num:ℚ)
  let z := fun i => ((x.rep i).num.natAbs:ℚ)
  let g := fun i => ((x.rep i).den:ℚ)
  have e : x=liftQ u y/liftQ u g := by
    have v : y/g=x.rep := by
      funext i
      exact Rat.num_div_den _
    rw [←show liftQ u (y/g) = liftQ u y / liftQ u g from mk_div y g,v]
    exact (mk_rep _).symm
  have k : ∀ᶠ i in u,y i=z i ∨ y i= -z i := by
    refine Eventually.of_forall fun i => ?_
    dsimp [y,z]
    rcases Int.natAbs_eq (x.rep i).num with e|e
    · left
      simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) e
    right
    simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) e
  rw [e]
  change liftQ u y/liftQ u g=liftQ u z/liftQ u g ∨
    liftQ u y/liftQ u g= -(liftQ u z/liftQ u g)
  rcases Ultrafilter.eventually_or.mp k with h|h
  · left
    exact congrArg (fun v => v/liftQ u g) (mk_eq_mk.mpr h)
  right
  have a : liftQ u y=liftQ u (-z) := mk_eq_mk.mpr h
  rw [a,map_neg,div_eq_mul_inv,div_eq_mul_inv,neg_mul]

#print axioms signed
end
end SigmaTableFactor
