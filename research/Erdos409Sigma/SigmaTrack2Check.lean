import SigmaTrack2Identify

/-! Eliminate the scalar by the uniform bound on the transported coordinates. -/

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
open SigmaGenericPair (pair)
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
open SigmaTripleStep (space chart Free Independent Cap Limited)
open SigmaJac3 (triple)
open SigmaTables (coords)
open SigmaThreeMin (Step)
variable {v w : ℤ}
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaTables (ringAt)
variable {t : Track u N} {W : Submodule (constants l) (U u)}
variable {x y s Y : U u} {i : ℤ}
variable {G : SigmaCorrespondence.Graph (U u)} {j : ℤ} {z₀ : U u}

lemma Track.Plane.check (H : t.Plane l) (r : t.Rigid l k)
    (f : G.Fixes (constants l))
    (c : G (variableAt u (t.A i)) (variableAt u (t.A j)))
    (h : G (variableAt u (t.Q i)) (variableAt u (t.Q j)))
    (a : G (variableAt u (t.A (i+1))) x) (b : G (variableAt u (t.Q (i+1))) y)
    (g : G (variableAt u (t.A (i+2))) s) (d : G (variableAt u (t.Q (i+2))) Y)
    (m : x∈ringAt l) (n : y∈ringAt l)
    (x₀ : Fit u t.box (width k N) x) (y₀ : Fit u t.box (width k N) y)
    (s₀ : Fit u t.box (width k N) s ∧ s∈t.hull l)
    (z₁ : Fit u t.box (width k N) Y ∧ Y∈t.hull l) :
    G (variableAt u (t.A (i+1))) (variableAt u (t.A (j+1))) ∧
      G (variableAt u (t.Q (i+1))) (variableAt u (t.Q (j+1))) := by
  obtain ⟨w,p,q,u₁,u₂⟩ := H.identify f c h a b m n
  rw [(G.eq a u₁).mp rfl] at x₀
  rw [(G.eq b u₂).mp rfl] at y₀
  rw [show i+2=i+1+1 by omega] at g d
  have e₀ := (t.edge (i+1)).transfer u₁ u₂ d g
  have j₀ := r (j+1) s Y w p s₀.2 z₁.2 ⟨q,e₀,x₀,y₀,s₀.1,z₁.1⟩
  simpa only [j₀,one_pow,div_one,one_mul] using And.intro u₁ u₂

#print axioms Track.Plane.check
end
end SigmaTrack3
