import SigmaVolumeModelAll

/-! A common nonzero factor in the determinants contributes zero by the product formula. -/

namespace SigmaTri
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Finset SigmaRank
open SigmaVolumeModel SigmaVolumeTest SigmaSum
variable {u : Ultrafilter ℕ} {T : ℕ → ℝ}
variable {I J : Type} [Fintype I] [Finite J]

lemma scaling {f : J → I → ℚ} {g h : J → ℚ} {z : ℚ}
    (n : ∀ j i, f j i≠0) (m : ∀ j,g j≠0) (w : z≠0) (e : ∀ j,h j=g j*z)
    (sel : Place ℚ → J) :
    ∑ᶠ v : Place ℚ, v.weight * (log (v.abv (h (sel v)))-penalty v (f (sel v))) ≤
      ∑ᶠ v : Place ℚ, v.weight * (log (v.abv (g (sel v)))-penalty v (f (sel v))) := by
  have a (d : J → ℚ) : HasMean (fun v : Place ℚ => log (v.abv (d (sel v))) - penalty v (f (sel v)))
      (∑ᶠ v : Place ℚ, v.weight * (log (v.abv (d (sel v))) - penalty v (f (sel v)))) :=
    ⟨(finiteSupport_log d sel).sub (finiteSupport_penalty n sel),rfl⟩
  have q := (a g).add (hasMean_log z)
  rw [add_zero] at q
  apply (a h).le q
  intro v
  rw [e,map_mul,Real.log_mul (v.abv.pos (m _)).ne' (v.abv.pos w).ne']
  exact le_of_eq (add_sub_right_comm _ _ _)

#print axioms scaling
end
end SigmaTri
