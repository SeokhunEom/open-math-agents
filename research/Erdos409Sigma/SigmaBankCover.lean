import SigmaBankPrime

/-! Union the local covers for one moving polynomial matrix label at a time. -/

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

abbrev Label := Finset (Family 2) × ℕ

def Valid (k C D n : ℕ) (z : Label) :=
  degreeSum z.1≤D ∧ z.2.Prime ∧ root k n<z.2 ∧ z.2≤C*root k n

variable [Fintype I] {C D : ℕ}

lemma one (a : 1<root k n) (b : 2*limit 2 k 5≤root k n)
    (w : Label) (h : Valid k C D n w) :
    ∃ S : Finset (Plane I),S.card≤C^2*D^Fintype.card I*root k n^2 ∧
      (∀ V∈S,Works (limit 2 k 5) (C*root k n) V) ∧
      ∀ x : I → ℤ,Box (n^5) x → GoodAt w.1 w.2 x → ∃ V∈S,rational x∈V := by
  obtain ⟨d,p,g,y⟩ := h
  obtain ⟨S,c,z,m⟩ := SigmaLinear.local_cover (h:=heightIndex 2 k 5) (I:=I)
    w.1 p g b (Nat.lt_succ_self _)
  refine ⟨S,?_,?_,?_⟩
  · exact c.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left y 2)
      (Nat.pow_le_pow_left d _)).trans_eq (by ring))
  · intro V i
    obtain ⟨q,t,l,e,f⟩ := z V i
    exact ⟨q,t,l,e.trans y,f⟩
  intro x t j
  apply m x _ j
  intro i
  exact (t i).trans (by exact_mod_cast SigmaLinear.scale 2 k 5 n rfl a)

#print axioms one
end
end SigmaBank
