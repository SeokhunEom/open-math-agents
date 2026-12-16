import SigmaCofactorGeneric

/-! A broad projection with two near-minimal cofactors has to lie on a short list of moving equations. -/

namespace SigmaCofactor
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
open SigmaGenericPair (pair atPoint column evaluate)
open SigmaLookup (Short Small)
open SigmaLong (eqn eqn_bi)
open SigmaAtlas (Bidegree)
open SigmaRigidPaths (OnAny)
open Polynomial
variable {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {c : ℕ → J} {h k m n : ℕ}
open SigmaTables (Broad atIndex input)
open SigmaSieve (Chain)
open SigmaOrbit (boundedHeight)
variable {A Q : ℕ → ℕ → ℕ} {j : ℕ}

abbrev start (Q A : ℕ → ℕ → ℕ) (j i : ℕ) := (Q i j,A i j)

lemma flipped (v : Generic l k (pair u q a)) : Generic l k (pair u a q) := by
  intro J c h
  have e : pair u a q=pair u q a ∘ Bool.not := by funext i;cases i <;> rfl
  rw [e]
  exact (v c h).comp Bool.not (by intro i j;cases i <;> cases j <;> decide)

def Marked (u : Ultrafilter ℕ) (N q a : ℕ → ℕ) (k : ℕ) :=
  ∃ (n : ℕ) (D : ℕ → Finset (Polynomial (ℤ[X]))),
    (∀ᶠ m in atTop,(D m).card^k ≤ m) ∧ (∀ m,∀ P∈D m,Bidegree n P) ∧
    ∀ᶠ i in u,OnAny (D (N i)) (q i) (a i)

theorem mark (s : ∀ᶠ i in u,Chain (N i) 2 (A i) (Q i))
    (a : Broad u N (start Q A 0))
    (ma : boundedHeight l (rate N) (variableAt u (atIndex A 0)))
    (mb : boundedHeight l (rate N) (variableAt u (atIndex A 1))) (k : ℕ) :
    Marked u N (atIndex Q 0) (atIndex A 0) k := by
  have p : ¬ Away u N (atIndex Q 0) (atIndex A 0) k := by
    intro h
    apply SigmaDouble.two_steps s _ (flipped (generic l h)) ma mb
    exact a.map (fun v : Bool → ℕ => (v false,v true)) (.of_forall fun _ => rfl)
  unfold Away at p
  push Not at p
  obtain ⟨n,D,h,t,f⟩ := p
  exact ⟨n,D,h,t,f⟩

#print axioms flipped
#print axioms mark
end
end SigmaCofactor
