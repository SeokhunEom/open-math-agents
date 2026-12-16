import SigmaDoubleCombine

/-! The sum of the individual rational gains is bounded by the joint Jacobian budget plus shared costs. -/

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

theorem total {s : A → ℕ} (hs : ∀ j,0<s j)
    (f : I → Mode → Fin 2 → ℚ) (g : I → Mode → ℚ)
    (p : I → Place ℚ → ℝ) (r : I → ℝ)
    (nf : ∀ i t j,f i t j≠0) (ng : ∀ i t,g i t ≠ 0)
    (m : ∀ i,HasMean (p i) (r i))
    (h : ∀ i v,∃ t,p i v ≤ log (v.abv (g i t)) - penalty v (f i t))
    {L : ℝ} (b : ∀ sel : Place ℚ → I → Mode,∑ᶠ v : Place ℚ,v.weight *
      (log (v.abv (volume (fun j => (s j:ℚ)) g (sel v))) -
        penalty v (join (fun j => (s j:ℚ)) f (sel v))) ≤ L) :
    (∑ i,r i) - expense s ≤ L := by
  choose sel e using combine hs f g p ng h
  have n (t : I → Mode) (j) : join (fun j => (s j:ℚ)) f t j≠0 := by
    rcases j with j|⟨i,j⟩
    · exact Nat.cast_ne_zero.mpr (hs j).ne'
    exact nf i _ j
  have right : HasMean (fun v : Place ℚ =>
      log (v.abv (volume (fun j => (s j:ℚ)) g (sel v))) -
        penalty v (join (fun j => (s j:ℚ)) f (sel v)))
      (∑ᶠ v : Place ℚ,v.weight *
      (log (v.abv (volume (fun j => (s j:ℚ)) g (sel v))) -
        penalty v (join (fun j => (s j:ℚ)) f (sel v)))) :=
    ⟨(finiteSupport_log _ sel).sub (finiteSupport_penalty n sel),rfl⟩
  exact (((hasMean_sum (s:=univ) (f:=p) (m:=r) (fun i _ => m i)).sub
    (hasMean_arch (expense s))).le right e).trans (b sel)

#print axioms total
end
end SigmaDouble
