import SigmaStackSpan

/-! A bounded algebraic element over an independent bounded pair needs only the bounded table field. -/

namespace SigmaStack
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
open SigmaLinear hiding rational
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
open SigmaGenericPair (pair)
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaThreeMin (Step)
open SigmaBorder (High Scale Order)
open SigmaShortRank (pool)
variable {I J : Type} {d k m n : ℕ} {f g h : ℕ → U u} {r : ℕ → ℕ → ℚ}
variable {a q b c z w : ℕ → ℕ → ℕ}
variable {x y t : U u} {W : Submodule (constants l) (U u)}

lemma restrict_pair {w : Bool → U u}
    (h : AlgebraicIndependent (Tables l) w)
    (m : ∀ i,w i∈small (rate_top l)) (n : x∈small (rate_top l))
    (d : x∈(adjoin (Tables l) (Set.range w)).acl) :
    x∈(adjoin (constants l) (Set.range w)).acl := by
  have g : AlgebraicIndependent (SigmaTables.localField l plain) w := h
  have i := g.restrictScalars (algebraMap (constants l) (SigmaTables.localField l plain)).injective
  rw [mem_acl]
  by_contra t
  have b : AlgebraicIndependent (constants l) (Sum.elim w (fun _ : Unit => x)) :=
    ai_sum_iff.mpr ⟨i,algebraicIndependent_unique_type_iff.mpr t⟩
  have s : ∀ j,Sum.elim w (fun _ : Unit => x) j∈small (rate_top l) := by
    rintro (j|_)
    · exact m j
    exact n
  exact algebraicIndependent_unique_type_iff.mp (ai_sum_iff.mp (SigmaTables.arbitrary b s)).2
    (mem_acl.mp d)

#print axioms restrict_pair
end
end SigmaStack
