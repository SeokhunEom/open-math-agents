import SigmaDriverExtend

/-! Isolate the successor rule and construct rich witnesses for listed prefixes. -/

namespace SigmaDriver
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)

open SigmaMinor (Bounded Rich cap)
open SigmaIndex (Mark Ratio Feasible Safe View)
open SigmaPad (Guard Anchor)
open SigmaForecast (Duo readAt Program)
open SigmaTree
open SigmaProbes (lift sample form Cube Relations tensor equation)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] {Z : I → U u}
variable {M : ℕ → Model I} {D : ℕ → ℕ → Duo I} {n : ℕ → ℕ}
variable {A Q : ℕ → ℕ → ℕ} {d k : ℕ}
variable {W : ℕ → (Cube I → ℚ) → Prop} {o : ℕ → I → ℚ}
variable {e f : ℕ → Duo I} {m : ℕ → ℕ}

structure Data (l : Tendsto N u atTop) (Z : I → U u) (M : ℕ → Model I)
    (W : ℕ → (Cube I → ℚ) → Prop) (o : ℕ → I → ℚ)
    (A Q : ℕ → ℕ → ℕ) : Prop where
  free : LinearIndependent (Tables l) Z
  box : ∀ᶠ i in u,(M i).box=N i^5
  low : Tendsto (fun i => (M i).low) u atTop
  short : Small u N plain M
  bounded : ∀ᶠ i in u,Bounded ((M i).box) (sample Z i)
  first : ∀ᶠ i in u,readAt (M i).seed (sample Z i) (A i 0) (Q i 0)
  big : ∀ j,Dash u N j → ∀ᶠ i in u,Large (M i).low (A i (j i)) (Q i (j i))
  guard : ∀ p : ℕ,p.Prime → ∃ x : ℕ → I → ℚ,Small u N plain x ∧
    ∀ᶠ i in u,Guard p (W i) (sample Z i) (o i) (M i).seed.1 (M i).seed.2 (x i)
  mark : ∀ᶠ i in u,Guard 3 (W i) (sample Z i) (o i) (M i).seed.1 (M i).seed.2 (M i).mark
  next : ∀ j,Dash u N j → ∀ e : ℕ → Duo I,Small u N plain e →
    (∀ᶠ i in u,readAt (e i) (sample Z i) (A i (j i)) (Q i (j i))) →
    ∃ f : ℕ → Duo I,Small u N plain f ∧ ∀ᶠ i in u,
      readAt (f i) (sample Z i) (A i (j i+1)) (Q i (j i+1)) ∧
      Edge (W i) (o i) (e i) (f i) ∧ ∃ r,Ratio (M i).low (f i) ((M i).next (e i)) r

def Trial (M : Model I) (W : (Cube I → ℚ) → Prop) (o x : I → ℚ)
    (A Q : ℕ → ℕ) (D : ℕ → Duo I) (j : ℕ) :=
  Run M W o x A Q D (j+1) ∧ Rich M.box (keep D (j+1))

lemma Data.trial (g : Data l Z M W o A Q)
    (s : Small u N plain D) (t : Small u N plain n)
    (r : ∀ᶠ i in u,Run (M i) (W i) (o i) (sample Z i) (A i) (Q i) (D i) (n i+1)) :
    ∀ᶠ i in u,Trial (M i) (W i) (o i) (sample Z i) (A i) (Q i) (D i) (n i) := by
  apply r.and
  apply SigmaMinor.rich (l:=l) (X:=sample Z) (by rw [SigmaProbes.lift_sample]; exact g.free)
    (g.short.map Model.box) g.bounded _ ((s.pair t).map (fun z => keep z.1 (z.2+1)))
  exact r.mono fun _ b => b.keep

#print axioms Data.trial
end
end SigmaDriver
