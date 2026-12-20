import SigmaBoxEnumerate

/-! The common algebraic field is contained in the bounded-height field, and its generators are bounded natural sequences. -/

namespace SigmaBox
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
open SigmaTables (Broad constants plain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {d k m n : ℕ} {z : Fin d → ℕ → ℕ} {r x y p : ℕ → ℕ} {f g : ℕ → Param d} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaLinear (Plane Batch Box GoodAt Works limit degreeSum rootIndex heightIndex index_pos allowance rational)
variable {R S : ℕ → ℕ → Prop} {d₀ : ℕ} {w : ℕ → I → ℕ} {c₀ : I → ℕ → Prop}
variable {g₀ : ℕ}
variable {S₀ : Set (U u)}
open SigmaTri (field Series Closed source val)
variable {T : Set (U u)} {L r₀ : ℕ → ℕ} {Q A Y₀ B : I → ℕ → ℕ}

def locus (l : Tendsto N u atTop) (T : Set (U u)) :=
  {x : U u | x ∈ field l T ∧ Natural u N x}

lemma generators (h : Series u N L r₀ Q A Y₀ B) (e : Closed l r₀ Q A Y₀ B T) :
    ∀ x∈T,Natural u N x := by
  intro x g
  rcases e.sub g with w|⟨j,rfl⟩
  · exact ⟨r₀,(h.cap.and h.high).mono fun i p =>
      p.1.trans (Nat.pow_le_pow_left p.2 _),w.symm⟩
  exact ⟨Q j,((h.cell j).and h.high).mono fun i p =>
    (SigmaTri.rootBound p.1).trans (Nat.pow_le_pow_left p.2 _),rfl⟩

lemma Natural.bounded (h : Natural u N X) (l : Tendsto N u atTop) :
    X∈small (rate_top l) := by
  obtain ⟨f,a,rfl⟩ := h
  exact SigmaDouble.nat_small l a

lemma algebraic_small (l : Tendsto N u atTop) (h : ∀ x∈T,Natural u N x) (w : X∈field l T) :
    X ∈ small (rate_top l) := by
  have b : adjoin (constants l) T ≤ SigmaTables.bounded l :=
    adjoin_le_iff.mpr fun x j => (h x j).bounded l
  obtain ⟨P,s,e⟩ := mem_acl.mp w
  rw [Polynomial.aeval_def,←Polynomial.eval_map] at e
  exact SigmaVojta.closed (rate_top l) (algebraMap (adjoin (constants l) T) (U u))
    (fun a => b a.property) P s e

#print axioms generators
#print axioms Natural.bounded
#print axioms algebraic_small
end
end SigmaBox
