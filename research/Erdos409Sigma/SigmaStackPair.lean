import SigmaStackSpan

/-! When a pair of independent coordinates moves inside one span it remains independent. -/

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
variable {V : Bool → U u}
variable (p : Stack u v)
variable (r₀ : ∀ x∈W,x∈(adjoin (constants l) (Set.range V)).acl)
variable (m₀ : ∀ j,variableAt u (a j)∈W) (m₁ : ∀ j,variableAt u (q j)∈W)
variable (m₂ : ∀ j,AlgebraicIndependent (Tables l) (pair u (a j) (q j)))
include p r₀ m₀ m₁ m₂

theorem Stack.free :
    AlgebraicIndependent (Tables (p.top l)) (pair v (gather a) (gather q)) := by
  obtain ⟨k,b⟩ := SigmaShortRank.generic l V
  have e (j : ℕ) : SigmaLookup.Generic l k (pair u (a j) (q j)) := by
    refine b _ ?_ (m₂ j)
    intro i
    apply r₀
    cases i
    · exact m₁ j
    exact m₀ j
  convert! p.generic l e using 1
  funext i
  cases i
  · exact (p.nat q).symm
  exact (p.nat a).symm

theorem Stack.inside [FiniteDimensional (constants l) W] (m : ∀ j,f j∈W) :
    p.hom f∈(adjoin (Tables (p.top l)) (Set.range (pair v (gather a) (gather q)))).acl := by
  have d (i : Bool) : pair v (gather a) (gather q) i∈
      (adjoin (Tables (p.top l)) (Set.range (p.copy ∘ V))).acl := by
    cases i
    · rw [show pair v (gather a) (gather q) false=p.hom (fun j => variableAt u (q j)) from
        (p.nat q).symm]
      exact p.basis V r₀ m₁
    rw [show pair v (gather a) (gather q) true=p.hom (fun j => variableAt u (a j)) from
      (p.nat a).symm]
    exact p.basis V r₀ m₀
  rw [SigmaSurfaceRank.exchange (p.free r₀ m₀ m₁ m₂) d]
  exact p.basis V r₀ m

#print axioms Stack.free
#print axioms Stack.inside
end
end SigmaStack
