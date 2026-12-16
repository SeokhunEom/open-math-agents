import SigmaTablesHeight

/-! At two light cofactor positions, a full-size generic sample necessarily violates one of the two arithmetic Jacobian estimates. -/

namespace SigmaTables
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
open SigmaSaving (entries Margin initial)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {Q A : ℕ → ℕ → ℕ} {m D k : ℕ}
open SigmaGenericPair (pair)
open SigmaOrbit (boundedHeight)
open SigmaThreeMin (Step)

lemma broad_record
    (s : ∀ᶠ i in u,SigmaSieve.Chain (N i) 2 (A i) (Q i))
    (d : Broad u N (input (atIndex A 0) (atIndex Q 0))) :
    Broad u N (record Q A 2) := by
  let t := fun (v : Option (Fin 2) → ℕ) (j : Bool) =>
    if j then v none/(v (some 0))^2 else v (some 0)
  apply d.map t
  filter_upwards [s] with i e
  funext j
  have p : 0<Q i 0 := (e.1 0 (by decide)).2.1.pos
  cases j
  · rfl
  exact (Nat.mul_div_cancel _ (pow_pos p 2)).symm

def Witness (l : Tendsto N u atTop) (a q r : ℕ → ℕ) (P Q : Partial l) :=
  ∃ B : ℕ → ℝ,(B=rate N ∨ B=rate q) ∧ ∃ x y : U u,
    IsAlgebraic (Surface l (pair u a q)) x ∧ IsAlgebraic (Surface l (pair u a q)) y ∧
    boundedHeight l (rate N) x ∧ boundedHeight l B y ∧
    ¬ boundedHeight l B (jac P Q (variableAt u r) x y)

theorem forced (s : ∀ᶠ i in u,SigmaSieve.Chain (N i) 2 (A i) (Q i))
    (d : Broad u N (input (atIndex A 0) (atIndex Q 0)))
    (g : Generic l k (pair u (atIndex A 0) (atIndex Q 0)))
    (ma : boundedHeight l (rate N) (variableAt u (atIndex A 0)))
    (mb : boundedHeight l (rate N) (variableAt u (atIndex A 1))) :
    ∃ P R : Partial l,axes P R (pair u (atIndex A 0) (atIndex Q 0)) ∧ Function.Commute P R ∧
      Witness l (atIndex A 0) (atIndex Q 0) (atIndex Q 1) P R := by
  have e : ∀ᶠ i in u,Step (N i) (atIndex Q 0 i) (atIndex A 0 i)
      (atIndex Q 1 i) (atIndex A 1 i) := s.mono fun _ t => step t
  obtain ⟨P,R,v,c⟩ := axes_exist (original g)
  have a := algebraic_next e s (broad_record s d) g ma mb
  have h := actual_height l (q:=atIndex Q 0) (e.mono fun _ t => t.src.qp.pos)
  refine ⟨P,R,v,c,violation (m:=2) e g v c ma mb h ?_ ?_ a⟩
  · exact e.mono fun _ t => log_le_nat t.src.scale t.src.lq.le
  filter_upwards [e] with i hi
  have k := log_le_nat hi.src.qp.pos hi.src.base
  rw [Nat.cast_pow,Real.log_pow] at k
  exact k

#print axioms broad_record
#print axioms forced
end
end SigmaTables
