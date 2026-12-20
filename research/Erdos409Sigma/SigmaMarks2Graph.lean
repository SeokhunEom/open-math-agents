import SigmaTrack2Equations

/-! A labelled polynomial graph of bounded degree contradicts conditional independence. -/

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
open SigmaRigidPaths (Seen Matches OnAny charts)
open SigmaTurning (Frame total)
open Polynomial
variable {L : ℕ → Finset (ℕ → Frame)} {Z : ℕ → ℕ → Frame}
variable {X Y' : ℕ → ℕ} {J₀ : Type} {c : ℕ → J₀}

lemma on_graph (l : Tendsto N u atTop) (c : ℕ → J₀) (P : J₀ → ℚ[X])
    (d : ∀ᶠ i in u,(P (c i)).natDegree < 4)
    (s : ∀ᶠ i in u,(P (c i)).eval (q i:ℚ)=(a i:ℚ)) :
    ¬AlgebraicIndependent (lookup l c) (pair u q a) := by
  intro g
  let F := adjoin (lookup l c) ({variableAt u q} : Set (U u))
  have x : variableAt u q∈F := subset_adjoin _ _ (by simp)
  let b := fun j i => (P (c i)).coeff j
  have m (j : ℕ) : liftQ u (b j) ∈ lookup l c :=
    read_mk.mpr (SigmaLookup.table u N c fun _ z => (P z).coeff j)
  have h : variableAt u a=∑ j∈range 4,liftQ u (b j)*variableAt u q^j := by
    unfold variableAt
    simp only [←map_pow,←map_mul,←map_sum]
    apply mk_eq_mk.mpr
    filter_upwards [s,d] with i r t
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,b]
    rw [←r,eval_eq_sum_range' t]
  apply SigmaShift.Free.out (q:=variableAt u q) (a:=variableAt u a) (K:=lookup l c) g
  rw [h]
  exact sum_mem fun j _ => mul_mem (F.algebraMap_mem (⟨_,m j⟩ : lookup l c)) (pow_mem x _)

#print axioms on_graph
end
end SigmaTrack3
