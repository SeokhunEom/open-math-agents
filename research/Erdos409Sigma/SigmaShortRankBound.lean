import SigmaShortRankStable

/-! Finite differential rank and a common height bound give finite linear dimension over table constants. -/

namespace SigmaShortRank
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
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
variable {I J T B : Type} {c : ℕ → J} {b : ℕ → B} {d k m r : ℕ}
variable {z : T → U u} {x : I → U u} {S : Set (U u)}

variable {W : Submodule (U u) Ω[(U u)⁄ℚ]}

theorem bound [FiniteDimensional (U u) W] (a : Robust l S k) (mp : 0< m)
    (rank : Module.finrank (U u) W≤ d) (x : Fin (limit (d+2) k m) → U u)
    (f : ∀ i,D ℚ (U u) (x i)∈W)
    (h : ∀ i, x i∈S) (b₀ : ∀ y∈S,y∈small (rate_top l))
    (v : IntegralList N m x) : ¬ LinearIndependent (constants l) x := by
  intro indep
  obtain ⟨p,y,np,e,b⟩ := v
  have dep (s : Fin (d+2) → Fin (limit (d+2) k m)) :
      ¬AlgebraicIndependent ℚ (fun j => liftQ u (fun i => (y i (s j):ℚ))) := by
    simp_rw [←e]
    exact scaled_dep rank p (x ∘ s) (fun j => f (s j))
  obtain ⟨P,n,r⟩ := uniform (fun i => SigmaLinear.rational (y i)) dep
  obtain ⟨c,hc,contra⟩ := linear l k mp y b P n r
  apply contra
  simp_rw [←e]
  exact (a.preserve h hc (promote l (fun i => b₀ _ (h i)) indep)).map' (LinearMap.mulLeft (pool l c) p)
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ np))


theorem finite_span [FiniteDimensional (U u) W] (a : Robust l S k) (mp : 0< m)
    (f : ∀ x∈S,D ℚ (U u) x∈W)
    (b₀ : ∀ y∈S,y∈small (rate_top l))
    (v : ∀ {I : Type} [Fintype I] (x : I → U u), (∀ i,x i∈S) → IntegralList N m x) :
    FiniteDimensional (constants l) (Submodule.span (constants l) S) := by
  obtain ⟨B,e,s,b⟩ := exists_linearIndependent (constants l) S
  rw [←s]
  apply Module.Finite.span_of_finite
  by_contra t
  have : Infinite B := Set.infinite_coe_iff.mpr t
  let d := Module.finrank (U u) W
  let ι : Fin (limit (d+2) k m) → B := fun i => Infinite.natEmbedding B i.val
  have inj : Function.Injective ι := (Infinite.natEmbedding B).injective.comp Fin.val_injective
  have hit (i) : (ι i).val∈S := e (ι i).property
  exact bound a mp (le_refl d) (Subtype.val ∘ ι) (fun i => f _ (hit i))
    hit b₀ (v _ hit) (b.comp _ inj)

#print axioms bound
#print axioms finite_span
end
end SigmaShortRank
