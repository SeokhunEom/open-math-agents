import SigmaSharpPrice

/-! At each place choose the better contribution from the reference and differential charts. -/

namespace SigmaSharp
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
open SigmaExcess (den_eq split_height)
open SigmaTables (Broad plain coords input atIndex record)
open SigmaOrbit (boundedHeight)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : ℚ} {a q b r M T k m n D K : ℕ} {ε C B : ℝ}
open SigmaDouble
variable {w : ℕ}

lemma choose_chart (h : Valid M a q w b r x y z) (v : Place ℚ) :
    ∃ t,localIncome M a q r x y z v ≤ log (v.abv (jaclog (M:ℚ) a q w b r x y z t)) -
      penalty v (row (a:ℚ) q w b r x y t) := by
  have n : M*(r:ℚ)≠0 := mul_ne_zero (Nat.cast_ne_zero.mpr h.pm.ne')
    (Nat.cast_ne_zero.mpr h.pr.ne')
  suffices ∃ t,localDen (M*z) v-2*(localDen x v+localDen y v)+
      arch v (realPart M a q r x y z) ≤
      log (v.abv (M*(r:ℚ)*jaclog (M:ℚ) a q w b r x y z t)) -
        penalty v (row (a:ℚ) q w b r x y t) by
    obtain ⟨t,s⟩ := this
    rw [map_mul,Real.log_mul (v.abv.pos n).ne' (v.abv.pos (h.jne t)).ne'] at s
    refine ⟨t,?_⟩
    unfold localIncome
    linarith only [s]
  cases v with
  | inf v =>
    simp only [localDen,zero_add,mul_zero,sub_zero]
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl))]
    exact real_chart h v
  | fin v =>
    have f : ¬(Place.fin v).IsInf := by intro e; cases e
    rw [arch_eq_zero f,add_zero]
    change ∃ t,localDen (M*z) v.place-2*(localDen x v.place+localDen y v.place) ≤ _
    rw [show localDen (M*z) v.place-2*(localDen x v.place+localDen y v.place) =
      earn ![x,y] (M*z) v.place by
      simp only [earn,Fin.sum_univ_two,Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [arch_eq_zero (by exact f),add_zero]]
    rcases lt_or_ge 0 (earn ![x,y] (M*z) v.place) with p|p
    · refine ⟨.probe,test (h.rne .probe) (mul_ne_zero n (h.jne .probe)) ?_ _ p⟩
      rw [←h.normal,SigmaDouble.factor]
      have r' : (r:ℚ)≠0 := Nat.cast_ne_zero.mpr h.pr.ne'
      field_simp
    obtain ⟨t,b⟩ := h.finite_pick v
    exact ⟨t,p.trans b⟩

#print axioms choose_chart
end
end SigmaSharp
