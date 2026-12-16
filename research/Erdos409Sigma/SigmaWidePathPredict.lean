import SigmaWidePathEvaluate

/-! The lifted equation and rational rule agree with the ultrafilter coordinates. -/

namespace SigmaWidePath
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
open SigmaCorrespondence (Triple Path)
open SigmaBranch (Form inputAt)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form} {f : ℕ → Rule}

def rule (l : Tendsto N u atTop) (f : ℕ → Rule) (d : ℕ) :=
  (lift l (fun n => (f n).1) d,lift l (fun n => (f n).2) d)

lemma predict (l : Tendsto N u atTop)
    (h : ∀ᶠ i in u,Fits d (f (N i)) ∧ Predicts (f (N i)) (a i) (q i) (r i) (z i)) :
    variableAt u z = aeval ![variableAt u a,variableAt u q,variableAt u r] (rule l f d).1 /
      aeval ![variableAt u a,variableAt u q,variableAt u r] (rule l f d).2 := by
  unfold rule
  dsimp only
  rw [evaluate l _ _ _ (h.mono fun _ t => t.1.1),evaluate l _ _ _ (h.mono fun _ t => t.1.2)]
  have g : liftQ u (fun i => eval (inputAt (a i) (q i) (r i)) (f (N i)).2)≠0 := by
    intro e
    obtain ⟨_,t,b⟩ := (h.and (mk_eq_zero.mp e)).exists
    exact t.2.1 b
  rw [eq_div_iff g,mul_comm]
  change liftQ u _ * liftQ u (fun i => (z i:ℚ))=_
  rw [←map_mul,←sub_eq_zero,←map_sub]
  apply mk_eq_zero.mpr
  filter_upwards [h] with i t
  rw [Pi.sub_apply,sub_eq_zero,Pi.mul_apply,mul_comm]
  exact t.2.2.symm

lemma vanish (l : Tendsto N u atTop)
    (h : ∀ᶠ i in u,SigmaSurfaceDegree.good (p (N i)) (a i) (q i) (r i)) :
    lift l p 17≠0 ∧ aeval ![variableAt u a,variableAt u q,variableAt u r] (lift l p 17)=0 := by
  refine ⟨nonzero l (h.mono fun _ t => ⟨t.2.2.1,t.1.ne_zero⟩),?_⟩
  rw [evaluate l _ _ _ (h.mono fun _ t => t.2.2.1)]
  exact mk_eq_zero.mpr (h.mono fun _ t => t.2.2.2.1)

#print axioms predict
#print axioms vanish
end
end SigmaWidePath
