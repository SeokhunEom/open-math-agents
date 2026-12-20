import SigmaFourthCapChart

/-! Any controlled match determines the next base up to a nonzero constant. -/

namespace SigmaFourthCap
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
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)
open SigmaLocalization (chart chart_mem)
open SigmaPackBox (Low Fit)

variable {G : SigmaCorrespondence.Graph (U u)} {x y s z : U u} {i j : ℤ}

lemma Track.identify (l : Tendsto N u atTop)
    (f : G.Fixes (constants l))
    (c : G (variableAt u (t.A i)) (variableAt u (t.A j)))
    (h : G (variableAt u (t.Q i)) (variableAt u (t.Q j)))
    (a : G (variableAt u (t.A (i+1))) x) (b : G (variableAt u (t.Q (i+1))) y)
    (m : x∈t.ring l) (n : y∈t.ring l) :
    ∃ w∈constants l,w≠0 ∧
      G (variableAt u (t.A (i+1))) (variableAt u (t.A (j+1))/w^2) ∧
      G (variableAt u (t.Q (i+1))) (w*variableAt u (t.Q (j+1))) := by
  have e := (t.edge i l).transfer c h b a
  have k : x*y^2=variableAt u (t.A (j+1))*variableAt u (t.Q (j+1))^2 :=
    add_right_cancel (e.trans (Eq.symm (t.edge j l)))
  obtain ⟨w,p,q,rfl⟩ := SigmaTableFactor.rigidity (l:=l) m.2 n.2
    ((t.single (j+1)).mono fun _ v => v.1) ((t.single (j+1)).mono fun _ v => v.2.1) k
    (SigmaExtended.outside f b (t.nonconstant _ l))
  exact ⟨w,p,q,(t.edge i l).next (t.edge j l) c h b (t.nz _) (t.nz _),b⟩

#print axioms Track.identify
end
end SigmaFourthCap
