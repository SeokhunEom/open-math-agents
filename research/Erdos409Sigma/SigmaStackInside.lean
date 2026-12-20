import SigmaStackAlternative

/-! Only the combined height, not a uniform row-wise height bound, is needed for descent. -/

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
variable {B K A Q : ℕ → ℕ}
open SigmaTripleStep (Cap)
open SigmaTables (Broad input)
variable {R D Z C : ℕ → ℕ} {V : Bool → U u}
variable {T : SigmaTrack3.Track u N}

abbrev bounded (l : Tendsto N u atTop) := small (rate_top l)
variable (p : Stack u v)
variable (r₀ : ∀ x∈W,x∈(adjoin (constants l) (Set.range V)).acl)
variable (m₀ : ∀ j,variableAt u (a j)∈W) (m₁ : ∀ j,variableAt u (q j)∈W)
variable (m₂ : ∀ j,AlgebraicIndependent (Tables l) (pair u (a j) (q j)))
include p r₀ m₀ m₁ m₂

lemma Stack.closure [FiniteDimensional (constants l) W]
    (s : ∀ᶠ i in v,Step (size N i) (gather q i) (gather a i) (gather z i) (gather b i))
    (m : ∀ j,f j∈W) (d : p.hom f∈bounded (p.top l)) :
    p.hom f∈belongs (p.top l) (gather a) (gather q) := by
  refine restrict_pair (p.free r₀ m₀ m₁ m₂) ?_ d (p.inside r₀ m₀ m₁ m₂ m)
  intro i
  cases i
  · exact SigmaDouble.nat_small (p.top l) (s.mono fun _ h => h.src.base)
  exact SigmaDouble.nat_small (p.top l) (s.mono fun _ h => h.src.other)

lemma Stack.prime [FiniteDimensional (constants l) W]
    (s : ∀ᶠ i in v,Step (size N i) (gather q i) (gather a i) (gather z i) (gather b i))
    (m : ∀ j,variableAt u (w j)∈W)
    (d : ∀ᶠ i in v,gather w i ≤ size N i^2) :
    variableAt v (gather w)∈belongs (p.top l) (gather a) (gather q) := by
  rw [←p.nat w]
  exact p.closure r₀ m₀ m₁ m₂ s m (by rw [p.nat];exact SigmaDouble.nat_small (p.top l) d)

#print axioms Stack.closure
#print axioms Stack.prime
end
end SigmaStack
