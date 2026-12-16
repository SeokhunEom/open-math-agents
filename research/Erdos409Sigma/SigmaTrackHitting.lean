import SigmaTrackEncode
import SigmaTrackObstruction

/-! A power-saving set of states hits every logarithmically long chain with the ten-ninths cap. -/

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

theorem hitting :
    ∃ (C k : ℕ) (V : ℕ → Finset ℕ),0 < C ∧ 0 < k ∧
      ∀ᶠ n in atTop,(V n).card^(k+1) ≤ n^k ∧
        ∀ m : ℕ,C*size n ≤ m → ∀ a q,Good n m a q →
          ∃ j ≤ 4*m+4,a j*q j^2∈V n := by
  obtain ⟨N,M,A,Q,f⟩ := encode
  obtain ⟨D,V,⟨k,h⟩,g⟩ := obstruction N M A Q
  refine ⟨D+1,k+1,V,Nat.succ_pos _,Nat.succ_pos _,?_⟩
  filter_upwards [h,eventually_ge_atTop D,eventually_gt_atTop 0] with n b d p
  refine ⟨SigmaPrefixList.relax (m:=k+1) (k:=k+1+1) p (by omega) b (by omega),?_⟩
  intro m e a q t
  obtain ⟨i,r,s,z⟩ := f n m a q
  by_contra! w
  apply g i
  · rw [ample,r,s]
    exact ⟨d,(Nat.mul_le_mul_right _ (Nat.le_succ _)).trans e,copy t z⟩
  rw [avoids,r,s]
  intro j l
  rw [(z j l).1,(z j l).2]
  exact w j l

#print axioms hitting
end
end SigmaTrack
