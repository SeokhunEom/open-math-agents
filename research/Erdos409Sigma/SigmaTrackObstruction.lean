import SigmaTrackLogarithmic
import SigmaTrackAvoid

/-! Every countably coded family has a single exceptional list hitting every long chain. -/

namespace SigmaTrack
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
open SigmaWidePath (Track suffix SmallChain)
open SigmaCorrespondence (Linear Both)
open SigmaRecurrence (atStep Follows)
variable {A T : ℕ → ℕ → ℕ} {d e m n j : ℕ} {a q r b z M p k : ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v : ℤ}
variable {s : Series u N}

theorem obstruction (N M : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) :
    ∃ (D : ℕ) (V : ℕ → Finset ℕ),RareList V ∧
      ∀ i,ample N M A Q D i → ¬avoids N M A Q V i := by
  by_contra h
  have : (avoid N M A Q).NeBot := by
    rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    rintro ⟨D,V,r,t⟩
    exact h ⟨D,V,r,t⟩
  let u := Ultrafilter.of (avoid N M A Q)
  have get {P : ℕ → Prop} (e : {i | P i} ∈ avoid N M A Q) : ∀ᶠ i in u,P i :=
    Ultrafilter.of_le _ e
  have a (D : ℕ) : ∀ᶠ i in u,ample N M A Q D i :=
    get ⟨D,_,rare_empty,fun _ p _ => p⟩
  have l : Tendsto N u atTop := tendsto_atTop.mpr fun D => (a D).mono fun _ p => p.1
  have m : Tendsto M u atTop := tendsto_atTop.mpr fun D => (a D).mono fun i p =>
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans p.2.1
  have b (p : ℕ → ℕ) (e : ∀ᶠ i in u,p i ≤ 4*M i+4) :
      Broad u N (fun i => A i (p i)*Q i (p i)^2) := by
    intro k V g
    have t : ∀ᶠ i in u,avoids N M A Q V i := get ⟨0,V,⟨k,g⟩,fun _ _ z => z⟩
    filter_upwards [t,e] with i y z using y (p i) z
  let s : Series u N := ⟨M,A,Q,m,(a 0).mono fun _ w => w.2.2,b⟩
  obtain ⟨C,t⟩ := s.logarithmic l
  obtain ⟨_,w,r⟩ := (t.and (a C)).exists
  exact w.not_ge r.2.1

#print axioms obstruction
end
end SigmaTrack
