import SigmaOrderedNoAnchor

/-! One orbit segment with a strict power bound on its initial support has correspondingly smaller rank over the rationals. -/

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

theorem one_rank (hp : 0 < h) (c : Fintype.card I ≤ 1)
    (l : Tendsto M u atTop)
    (e : ∀ n,Window D₀ h (M n) 1 (X n) (r n) (z n) (q n) (a n) (y n) (b n))
    (f : Flow (Z u X) (Z u q) (Z u a))
    (w : W = keep (read (anchorField (N u (fun _ => 1))) (Z u X) (Z u q))) :
    Fintype.card (Idx W) < D₀+1 := by
  by_contra! t
  obtain ⟨d,v⟩ := coordinates (basis w)
  have p : ∀ i, Z u (trim z (Roots W)) i ∈ Hull (chosen u (fun _ => 1) X q W) := by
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
      simpa only [b,↓reduceIte,anchorField,SigmaSaving.lift_one] using translated w v () i j
  have t0 : (0:ℝ) < 1/(h:ℝ)/2 := by positivity
  have g := (boxes e u W).bonus (rate_top l) (sizes e l W) d v
    (fun j => cofactors w f j.val) p k (fixed w f v) t0
  obtain ⟨n,m,b⟩ := (g.and ((rate_top l).eventually
    (eventually_gt_atTop (charge ℚ ℚ/(1/(h:ℝ)/2))))).exists
  have u' : (1/(h:ℝ))*rate M n ≤ balance 1 (trim (constant (fun _ => 1)) (Params W) n)
      (trim z (Roots W) n) (trim r (Roots W) n) (trim y (Steps W) n) :=
    (e n).single_bound hp c W (no_anchor w) t
  have t' := (div_lt_iff₀ t0).mp b
  linarith only [t',m,u']

#print axioms one_rank
end
end SigmaOrdered
