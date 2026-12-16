import SigmaOrderedTrim

/-! The full collection of coordinates over a common short window has rank strictly less than the target number of observations. -/

namespace SigmaOrdered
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
open SigmaSaving (Box Boxes Flow balance)
open SigmaUltralog (Z N N_add)
variable {A I J T : Type} {D₀ h : ℕ} {u : Ultrafilter ℕ}
variable {M B : ℕ → ℕ} {X r z : ℕ → I → ℕ} {q a y b : ℕ → J → ℕ}
variable {W : Set (Index Unit I J)}
variable [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

theorem rank (hp : 0 < h) (c : 7*h ≤ Fintype.card I)
    (l : Tendsto M u atTop)
    (e : ∀ n,Window D₀ h (M n) (B n) (X n) (r n) (z n) (q n) (a n) (y n) (b n))
    (f : Flow (Z u X) (Z u q) (Z u a))
    (w : W = keep (read (anchorField (N u B)) (Z u X) (Z u q))) :
    Fintype.card (Idx W) < (D₀+1)*Fintype.card I := by
  by_contra! t
  obtain ⟨d,v⟩ := coordinates (basis w)
  have p : ∀ i, Z u (trim z (Roots W)) i ∈ Hull (chosen u B X q W) := by
    intro i
    change Z u z i.val ∈ _
    rw [offset e]
    exact sub_mem (contains w (root i.val)) (contains w (par ()))
  have k : ∀ i j : ↥(Roots W),d (.inr (.inl i)) (Z u (trim z (Roots W)) j) =
      @ite (U u) (i=j) (Classical.propDecidable _) (1 / N u (fun _ => 1)) 0 := by
    intro i j
    change d _ (Z u z j.val) = _
    rw [offset e,SigmaSaving.lift_one,div_one]
    by_cases b : i=j <;>
      simpa only [b,↓reduceIte] using translated w v () i j
  have g := (boxes e u W).bonus (rate_top l) (sizes e l W) d v
    (fun j => cofactors w f j.val) p k (fixed w f v) (ε:=1/2) (by norm_num)
  obtain ⟨n,m,b⟩ := (g.and ((rate_top l).eventually
    (eventually_gt_atTop (2*charge ℚ ℚ)))).exists
  have u' : rate M n ≤ balance 1 (trim (constant B) (Params W) n)
      (trim z (Roots W) n) (trim r (Roots W) n) (trim y (Steps W) n) :=
    (e n).lower hp c W t
  linarith

#print axioms rank
end
end SigmaOrdered
