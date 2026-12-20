import SigmaBankCover

/-! Absorb a list of admissible labels into one lookup of rational proper subspaces. -/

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

variable [Fintype I] {C D : ℕ}

lemma union (a : 1<root k n) (b : 2*limit 2 k 5≤root k n)
    (e : C≤root k n) (W : Finset Label) (h : W.card*(C^2*D^Fintype.card I)≤root k n) :
    ∃ S : Finset (Plane I),SigmaLinear.SmallCover (limit 2 k 5) k n S ∧
      ∀ w∈W,Valid k C D n w → ∀ x : I → ℤ,Box (n^5) x → GoodAt w.1 w.2 x →
        ∃ V∈S,rational x∈V := by
  let A := W.filter (Valid k C D n)
  choose! S m y z using fun w v => one (I:=I) (C:=C) (D:=D) a b w v
  refine ⟨A.biUnion S,⟨?_,?_⟩,?_⟩
  · have g : (A.biUnion S).card ≤ W.card*(C^2*D^Fintype.card I)*root k n^2 := by
      rw [mul_assoc]
      apply (card_biUnion_le_card_mul A S _ (fun i s => m i (mem_filter.mp s).2)).trans
      exact Nat.mul_le_mul_right _ (card_filter_le ..)
    exact (Nat.pow_le_pow_left g _).trans (allowance 2 k n rfl a h).1
  · intro V s
    obtain ⟨w,r,t⟩ := mem_biUnion.mp s
    obtain ⟨d,p,l,v,q⟩ := y w (mem_filter.mp r).2 V t
    exact ⟨d,p,l,(Nat.pow_le_pow_left v _).trans (allowance 2 k n rfl a e).2,q⟩
  intro w s v x c g
  obtain ⟨V,r,t⟩ := z w v x c g
  exact ⟨V,mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨s,v⟩,r⟩,t⟩

#print axioms union
end
end SigmaBank
