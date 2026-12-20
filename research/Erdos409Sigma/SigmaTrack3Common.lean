import SigmaTrack3Surfaces
import SigmaTrack3Exchange

/-! All coordinates belong to one algebraic closure along the independent track. -/

namespace SigmaTrack3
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
open SigmaTables (exps expansion witness)
open SigmaCoding3 (Quad)
open SigmaWidePath (Tables suffix indexed select)
open SigmaConvert3 (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
open SigmaTripleStep (space chart Free Independent Cap Limited)
open SigmaJac3 (triple)
open SigmaTables (coords)
open SigmaThreeMin (Step)
variable {v w : ℤ}
open SigmaPlace (prime_nz place table_mem)
open SigmaTables (ringAt)
variable (t : Track u N) (v : ℤ)

def Track.Full (l : Tendsto N u atTop) := ∀ i,t.free i l

variable {t : Track u N}
variable (g : t.Full l)
include g

lemma Track.Full.same (v w : ℤ) (a : v ≤ w) : t.field w l=t.field v l := by
  have h (k : ℕ) : t.field (v+k) l=t.field v l := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,←add_assoc,t.exchange _ (g _),ih]
  simpa only [show v+((w-v).toNat : ℤ)=w by omega] using h (w-v).toNat

lemma Track.Full.equal (v w : ℤ) : t.field w l=t.field v l := by
  rcases le_total v w with b|b
  · exact g.same v w b
  exact (g.same w v b).symm

lemma Track.Full.inside (v w : ℤ) (j : Fin 3) : t.triad w j∈t.field v l := by
  rw [←g.equal v w]
  exact le_acl _ (subset_adjoin _ _ ⟨j,rfl⟩)

lemma Track.Full.ai (v : ℤ) : AlgebraicIndependent (Tables l) (t.triad v) :=
  SigmaTripleStep.full (g v) (t.step v) (t.step (v+1)) (Or.inl rfl)

lemma Track.Full.nonconstant (v : ℤ) : variableAt u (t.Q v)∉constants l := by
  intro m
  have i : AlgebraicIndependent (constants l) (t.triad v) := g v
  apply i.transcendental 1
  exact isAlgebraic_algebraMap (⟨_,m⟩ : constants l)

#print axioms Track.Full.equal
#print axioms Track.Full.inside
#print axioms Track.Full.ai
#print axioms Track.Full.nonconstant
end
end SigmaTrack3
