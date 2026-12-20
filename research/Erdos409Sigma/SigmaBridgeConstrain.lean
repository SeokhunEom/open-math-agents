import SigmaBridgeDependent
import SigmaFourthTranscendental

/-! Two successive transitions after a fourth power force dependence of the two initial factors. -/

namespace SigmaBridge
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
open ArithmeticJacobian
open SigmaSaving (Axis join rat multipliers balance shared large_unit swap_root profit columns
  root_dual prime_dual front blocks slopes_det diag roots)
open SigmaTall (Chart point factor Cell)
open SigmaUltralog (Z)
open SigmaTables (constants plain input Broad coords Surface)
open SigmaOrbit (boundedHeight)
open SigmaGenericPair (pair)
variable {p : ℕ → Path} {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}

theorem constrain (h : ∀ᶠ i in u,Fit (N i) (p i))
    (w : Broad u N (input (Path.x ∘ p) (Path.t ∘ p)))
    (ma : boundedHeight l (rate N) (variableAt u (Path.x ∘ p)))
    (mt : boundedHeight l (rate N) (variableAt u (Path.t ∘ p))) :
    ¬AlgebraicIndependent (constants l) (pair u (Path.x ∘ p) (Path.t ∘ p)) := by
  intro i
  have s : ∀ᶠ j in u,SigmaFourth.Step (N j) ((Path.t ∘ p) j) ((Path.x ∘ p) j)
      ((Path.q ∘ p) j) ((Path.a ∘ p) j) := by
    filter_upwards [h] with j v
    refine ⟨v.first,v.root,v.next.ap,?_,v.next.low,v.tle,
      v.xle.trans (Nat.pow_le_pow_right v.mp (by decide)),v.eq⟩
    intro M m b
    exact (v.next.px.coprime_iff_not_dvd.mpr
      (fun d => (b.trans_lt v.next.low).not_ge (Nat.le_of_dvd m d))).symm
  have z := SigmaFourth.transcendental s w i ma mt
  let f := pair u (Path.x ∘ p) (Path.t ∘ p)
  let r := variableAt u (Path.q ∘ p)
  have j : AlgebraicIndependent (constants l) (Sum.elim f (fun _ : Unit => r)) :=
    ai_sum_iff.mpr ⟨i,algebraicIndependent_unique_type_iff.mpr z⟩
  apply dependence l h (w.map (fun v => fun b => if b then v none else v (some 0))
    (.of_forall fun _ => rfl))
  let k : Option (Fin 2) → Bool ⊕ Unit := fun i =>
    i.elim (.inl true) (fun m => if m=0 then .inl false else .inr ())
  convert! j.comp k (by unfold k;decide : Function.Injective k) using 1
  funext b
  rcases b with _|b
  · rfl
  fin_cases b <;> rfl

#print axioms constrain
end
end SigmaBridge
