import SigmaJac3Slice

/-! A triangular nonvanishing criterion for three algebraically independent coordinates. -/

namespace SigmaJac3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaVolume3 (field cube Good Dual Works Rule plot dets)
open SigmaThreeMin (Step)
open SigmaLocal3 (Valid Mode input stage slope price gross score)
open SigmaCorrespondence (phi)
open SigmaBorder (High Scale Order)
open SigmaPlace (prime_nz)
open SigmaExcess (den_eq)
variable {a q r b z c t : ℕ → ℕ} {D : Fin 3 → Partial l} {X : Fin 3 → U u}
variable {x y w Y : U u} {k K : ℕ} {ε α β γ : ℝ}


lemma triple_ai {P Q : Partial l}
    (r₀ : Transcendental (constants l) (variableAt u r))
    (p : P (variableAt u r)=0) (q : Q (variableAt u r)=0)
    (n : P (variableAt u b)≠0) (m : Q (variableAt u b)=0)
    (e : Q (variableAt u z)≠0) :
    AlgebraicIndependent (constants l) (coords u (triple b r z)) := by
  let R := fun _ : Unit => variableAt u r
  let B := Sum.elim R (fun _ : Unit => variableAt u b)
  have y : AlgebraicIndependent (constants l) R :=
    algebraicIndependent_unique_type_iff.mpr r₀
  have i : AlgebraicIndependent (constants l) B := by
    apply ai_sum_iff.mpr
    refine ⟨y,algebraicIndependent_unique_type_iff.mpr ?_⟩
    intro h
    apply n
    apply deriv_zero_of_isAlgebraic_adjoin h
    rintro _ ⟨_,rfl⟩
    exact p
  have d : AlgebraicIndependent (constants l) (Sum.elim B (fun _ : Unit => variableAt u z)) := by
    apply ai_sum_iff.mpr
    refine ⟨i,algebraicIndependent_unique_type_iff.mpr ?_⟩
    intro h
    apply e
    apply deriv_zero_of_isAlgebraic_adjoin h
    rintro _ ⟨u|u,rfl⟩
    · exact q
    exact m
  let f : Fin 3 → (Unit ⊕ Unit) ⊕ Unit := ![.inl (.inr ()),.inl (.inl ()),.inr ()]
  convert! d.comp f (by unfold f;decide : Function.Injective f) using 1
  funext j
  fin_cases j <;> rfl

variable (h : Context a q r b r c z D)
include h


theorem Context.propagate (co : Function.Commute (D 0) (D 1))
    (mz : variableAt u z∈field l (triple a q r)) :
    AlgebraicIndependent (constants l) (coords u (triple b r z)) := by
  have j : AlgebraicIndependent (SigmaTables.localField l plain) (coords u (triple a q r)) := h.free
  have i := j.restrictScalars (algebraMap (constants l) (SigmaTables.localField l plain)).injective
  exact triple_ai (i.transcendental 2) h.fixed (h.slice co mz).qr h.nb h.second_b (h.live co mz)

#print axioms triple_ai
#print axioms Context.propagate
end
end SigmaJac3
