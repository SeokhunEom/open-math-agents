import SigmaRemovePlane
import SigmaCertificatesAvoid

/-! A common prime constraint and a subpower list of moving univariate certificates. -/

namespace SigmaBank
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
open SigmaWidePath (Tables suffix)
open SigmaRecurrence (atStep Follows companion block)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure)
open SigmaCorrespondence (Linear)
open SigmaTrack3 (Track)
open SigmaTripleStep (Cap)
open SigmaGenericPair (pair)
variable {d e m n j k : ℕ} {M p b q a r : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v w : ℤ}
variable {x y : U u} {t : Track u N}
open SigmaRewind (Series Center Middle)
variable {s : Series u N}
open SigmaTurning (Frame total)
open SigmaRigidPaths (Matches)
variable {h : ℕ} {L : Finset (ℕ → Frame)} {T Y : ℕ → ℕ} {K : ℕ → ℕ}
open SigmaLinear (Plane Family Batch Box GoodAt Works limit degreeSum rootIndex heightIndex index_pos allowance rational)
open SigmaCertificates (Constraint)
variable {I J : Type} {z : ℕ → I → ℕ} {c₀ : I → ℕ → Prop} {d₀ : ℕ}

lemma all_rows (s : Finset I) (f : I → ℕ → ℕ → Prop)
    (a : ∀ j,Constraint u N (f j)) :
    Constraint u N (fun i p => ∀ j∈s,f j i p) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,.of_forall fun _ => ⟨1,one_pos,by simp,by simp⟩⟩
  | @insert j s _ ih =>
    simpa only [Finset.forall_mem_insert] using (a j).and ih

variable [Fintype I]

theorem batch (v : ∀ j,SigmaCertificates.Chart u N a q (fun i => z i j)) :
    ∃ A : ℕ → Finset (Family 2),Small u N plain A ∧
      (∃ C : ℕ,∀ i,degreeSum (A i)≤C) ∧
      Constraint u N (fun i p => GoodAt (A i) p (fun j => (z i j:ℤ))) := by
  let A (i : ℕ) := univ.image fun j => (v j).P i
  have y : Small u N plain (fun i j => (v j).P i) :=
    SigmaLookup.tuple fun j => (v j).few
  refine ⟨A,y.map fun b => univ.image b,⟨Fintype.card I * ∑ j,(v j).d,?_⟩,?_⟩
  · intro i
    apply (sum_le_card_nsmul (A i) (fun p : Family 2 => p.natDegree) (∑ j,(v j).d) ?_).trans
    · simpa only [smul_eq_mul,card_univ] using Nat.mul_le_mul_right (∑ j,(v j).d)
        (show (A i).card ≤ (univ : Finset I).card from card_image_le)
    intro x h
    obtain ⟨j,b,rfl⟩ := mem_image.mp h
    exact ((v j).degree i).trans (single_le_sum (fun j _ => Nat.zero_le ((v j).d)) b)
  obtain ⟨k,h⟩ := all_rows univ _ (fun j => (v j).constraint)
  refine ⟨k,?_⟩
  filter_upwards [h] with i e
  obtain ⟨n,p,q₀,f⟩ := e
  refine ⟨n,p,q₀,fun m w => ⟨![(a i:ℤ),(q i:ℤ)],fun j =>
    ⟨_,mem_image_of_mem (fun j => (v j).P i) (mem_univ j),?_⟩⟩⟩
  have g := f m w j (mem_univ j)
  refine ⟨g.1,fun b => g.2 ?_⟩
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr b

#print axioms all_rows
#print axioms batch
end
end SigmaBank
