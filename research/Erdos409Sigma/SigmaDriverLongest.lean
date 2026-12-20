import SigmaDriverData

/-! Maximize the realized horizon under the determinant constraint. -/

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

theorem Data.longest (g : Data l Z M W o A Q) :
    ∃ n : ℕ → ℕ,∃ D : ℕ → ℕ → Duo I,
    (∀ᶠ i in u,Trial (M i) (W i) (o i) (sample Z i) (A i) (Q i) (D i) (n i)) ∧
    ∀ i j E,j≤ N i → Trial (M i) (W i) (o i) (sample Z i) (A i) (Q i) E j → j≤ n i := by
  let P (i j : ℕ) := ∃ E,Trial (M i) (W i) (o i) (sample Z i) (A i) (Q i) E j
  let n i := Nat.findGreatest (P i) (N i)
  have q : ∀ᶠ i in u,P i 0 := by
    have a := g.trial (n:=fun _ => 0) (g.short.map fun m _ => m.seed)
      (table u N plain (fun _ _ => 0)) (by
        filter_upwards [g.first,g.big _ (SigmaRange.const l 0)] with i b h
        exact run_one b h)
    exact a.mono fun _ w => ⟨_,w⟩
  have t : ∀ᶠ i in u,∃ E,Trial (M i) (W i) (o i) (sample Z i) (A i) (Q i) E (n i) :=
    q.mono fun i a => Nat.findGreatest_spec (P:=P i) (Nat.zero_le _) a
  choose! D v using fun i (h : P i (n i)) => h
  refine ⟨n,D,t.mono v,?_⟩
  intro i j E y r
  exact Nat.le_findGreatest (P:=P i) y ⟨E,r⟩

#print axioms Data.longest
end
end SigmaDriver
