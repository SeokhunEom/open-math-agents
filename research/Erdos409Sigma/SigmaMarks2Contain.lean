import SigmaMarks2Rank
import SigmaMarks2Backward

/-! With no free triple the next pair remains algebraic over the preceding pair, including a drop in dimension. -/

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

lemma Track.retain (t : Track u N) (v : ℤ) (l : Tendsto N u atTop)
    (n : ¬t.free v l) : t.surface (v+1) l≤t.surface v l := by
  have a : variableAt u (t.A v)∈t.surface v l := SigmaSharp.source_mem l _ _ true
  have q : variableAt u (t.Q v)∈t.surface v l := SigmaSharp.source_mem l _ _ false
  by_cases d : t.pure l v
  · have m := SigmaTripleStep.dependent d n
    have b := SigmaSharp.out_mem (t.step v) a q m
    unfold Track.surface belongs
    conv_rhs => rw [←acl_acl]
    apply acl_mono
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨j,rfl⟩
    cases j
    · exact m
    exact b
  let x := variableAt u (t.A (v+1))*variableAt u (t.Q (v+1))^2
  have y : x∈t.surface (v+1) l := mul_mem (SigmaSharp.source_mem l _ _ true)
    (pow_mem (SigmaSharp.source_mem l _ _ false) 2)
  have e := pin (Track.drop l d (by omega : v≤v+1)) (t.state l _) y
  change t.surface (v+1) l=(adjoin (constants l) {x}).acl at e
  rw [e]
  unfold Track.surface belongs
  conv_rhs => rw [←acl_acl]
  apply acl_mono
  apply adjoin_le_iff.mpr
  apply Set.singleton_subset_iff.mpr
  have k : x+1∈t.surface v l := by
    rw [show x+1=_ from t.edge v]
    exact mul_mem (add_mem a (one_mem _)) (add_mem (add_mem (pow_mem q 2) q) (one_mem _))
  simpa using sub_mem k (one_mem (t.surface v l))

lemma Track.segment (l : Tendsto N u atTop) (a : v≤w)
    (h : ∀ i : ℤ,v≤ i → i < w → ¬t.free i l) :
    t.surface w l≤t.surface v l := by
  have e (n : ℕ) (q : v+n≤w) : t.surface (v+n) l≤t.surface v l := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,←add_assoc]
      exact (t.retain _ l (h _ (by omega) (by omega))).trans (ih (by omega))
  simpa only [show v+((w-v).toNat:ℤ)=w by omega] using e (w-v).toNat (by omega)

#print axioms Track.retain
#print axioms Track.segment
end
end SigmaTrack3
