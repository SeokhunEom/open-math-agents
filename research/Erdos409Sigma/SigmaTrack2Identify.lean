import SigmaTrack2Uniform

/-! An isomorphism matching one pair can only rescale the next pair by a table constant. -/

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

lemma Track.Plane.nonconstant (g : t.Plane l) (v : ℤ) : variableAt u (t.Q v)∉constants l := by
  intro m
  apply (g.ai v).transcendental false
  exact isAlgebraic_algebraMap (⟨_,m⟩ : constants l)

lemma Track.Plane.identify (g : t.Plane l)
    (f : G.Fixes (constants l))
    (c : G (variableAt u (t.A i)) (variableAt u (t.A j)))
    (h : G (variableAt u (t.Q i)) (variableAt u (t.Q j)))
    (a : G (variableAt u (t.A (i+1))) x) (b : G (variableAt u (t.Q (i+1))) y)
    (m : x∈ringAt l) (n : y∈ringAt l) :
    ∃ w∈constants l,w≠0 ∧
      G (variableAt u (t.A (i+1))) (variableAt u (t.A (j+1))/w^2) ∧
      G (variableAt u (t.Q (i+1))) (w*variableAt u (t.Q (j+1))) := by
  have e := (t.edge i).transfer c h b a
  have k : x*y^2=variableAt u (t.A (j+1))*variableAt u (t.Q (j+1))^2 :=
    add_right_cancel (e.trans (Eq.symm (t.edge j)))
  obtain ⟨w,p,q,rfl⟩ := SigmaTableFactor.rigidity (l:=l) m n
    ((t.single (j+1)).mono fun _ v => v.1) ((t.single (j+1)).mono fun _ v => v.2.1) k
    (SigmaExtended.outside f b (g.nonconstant _))
  exact ⟨w,p,q,(t.edge i).next (t.edge j) c h b (t.nz _) (t.nz _),b⟩

#print axioms Track.Plane.nonconstant
#print axioms Track.Plane.identify
end
end SigmaTrack3
