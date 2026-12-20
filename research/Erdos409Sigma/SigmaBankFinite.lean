import SigmaBankColumns

/-! Uniform finite-dimensionality for all bounded natural observations in the relative closure of a pair. -/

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
open SigmaShortRank (Robust robust promote)
open SigmaSharp (belongs)
variable {S : Set (U u)}

theorem finite (l : Tendsto N u atTop)
    (ma : variableAt u a∈small (rate_top l))
    (mq : variableAt u q∈small (rate_top l))
    (z : ∀ x∈S,x∈belongs l a q)
    (b₀ : ∀ x∈S,∃ f : ℕ → ℕ,(∀ᶠ i in u,f i≤N i^5) ∧ variableAt u f=x) :
    FiniteDimensional (constants l) (Submodule.span (constants l) S) := by
  obtain ⟨k,r⟩ := robust (l:=l) (z:=pair u a q) (S:=S) z
  obtain ⟨B,e,s,b⟩ := exists_linearIndependent (constants l) S
  rw [←s]
  apply Module.Finite.span_of_finite
  by_contra t
  have : Infinite B := Set.infinite_coe_iff.mpr t
  let ι : Fin (limit 2 k 5) → B := fun i => Infinite.natEmbedding B i.val
  have inj : Function.Injective ι := (Infinite.natEmbedding B).injective.comp Fin.val_injective
  have hit (i) : (ι i).val∈S := e (ι i).property
  choose f g h using fun i => b₀ _ (hit i)
  have p : (fun j => variableAt u (f j))=Subtype.val ∘ ι := funext h
  have m (i) : variableAt u (f i)∈S := by rw [h];exact hit i
  apply columns l ma mq r f m (fun i => z _ (m i)) g
  rw [p]
  exact b.comp _ inj

#print axioms finite
end
end SigmaBank
