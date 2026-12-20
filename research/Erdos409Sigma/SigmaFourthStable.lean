import SigmaFourthCutoff
import SigmaFourthContain

/-! Two nested spaces for the fourth-power bracket. Only the smaller one needs a dimension bound. -/

namespace SigmaFourth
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
open ArithmeticJacobian SigmaSum
open SigmaTables (constants plain input Surface Broad Partial axes jac ringAt)
open SigmaOrbit (piece boundedHeight)
open SigmaGenericPair (pair)
open SigmaJacobianPlane (plane plane_act)
open SigmaBracketBound (fieldAt)
variable {u : Ultrafilter ℕ} {N a q b r : ℕ → ℕ} {l : Tendsto N u atTop}
variable {P Q : Partial l} {A : Set (U u)} {X Y : U u} {H : ℕ → ℝ}

structure Window (a q r b : ℕ → ℕ) (P Q : Partial l) (A : Set (U u)) : Prop where
  step : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i)
  broad : Broad u N (input a q)
  indep : AlgebraicIndependent (lookup l plain) (pair u a q)
  ma : boundedHeight l (rate N) (variableAt u a)
  mq : boundedHeight l (rate N) (variableAt u q)
  dual : axes P Q (pair u a q)
  fin : A.Finite
  start : Set.range (pair u a q) ⊆ A
  inc : A ⊆ (constants l : Set (U u)) ∪ Set.range (pair u a q)
  out : variableAt u r∈fieldAt A

abbrev low (l : Tendsto N u atTop) (A : Set (U u)) :=
  Submodule.span (constants l) (piece l (rate N) A)

def free (l : Tendsto N u atTop) (A : Set (U u)) := {x | x∈fieldAt A ∧ x∈regular l}

abbrev high (l : Tendsto N u atTop) (A : Set (U u)) :=
  Submodule.span (constants l) (free l A)

variable (s : Window a q r b P Q A)
include s

lemma Window.keep (t : ∀ᶠ i in u,0≤ H i) (m : X∈piece l (rate N) A) (n : Y∈piece l H A) :
    jac P Q (variableAt u r) X Y∈piece l H A :=
  ⟨s.dual.member s.inc s.out m.1 n.1,cutoff s.step s.broad s.indep s.ma s.mq s.dual t
    (SigmaTables.within s.inc m.1) (SigmaTables.within s.inc n.1) m.2 n.2⟩

lemma Window.finite : FiniteDimensional (constants l) (low l A) :=
  SigmaShortRank.finite_piece (m:=1) s.fin s.inc (.of_forall fun _ => by simp)

lemma Window.action (h : Function.Commute P Q) :
    SigmaOrbit.Action (plane (variableAt u r) h) (low l A) (high l A) := by
  refine ⟨SigmaJacobianPlane.span_stable _ ?_,Submodule.span_mono ?_,SigmaOrbit.mixed _ ?_⟩
  · intro X m Y n
    rw [plane_act]
    exact Submodule.subset_span (s.keep (.of_forall fun _ => Real.log_natCast_nonneg _) m n)
  · exact fun _ i => ⟨i.1,i.2.1⟩
  intro X m Y n
  obtain ⟨B,p,b⟩ := raised l n.2
  have e := s.keep (Y:=Y) p m ⟨n.1,b⟩
  rw [plane_act]
  exact Submodule.subset_span ⟨e.1,e.2.1⟩

#print axioms Window.keep
#print axioms Window.finite
#print axioms Window.action
end
end SigmaFourth
