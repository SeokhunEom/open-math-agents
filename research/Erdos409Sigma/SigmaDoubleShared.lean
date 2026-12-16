import SigmaDoubleBenefit

/-! Charge the shared parameters just once for the whole product. -/

namespace SigmaDouble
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
open SigmaThreeMin (Step phi)
variable {n M a q b r w k K : ℕ} {x y z : ℚ} {v : FinPlace ℚ}
variable {F I A : Type} [Field F] [Fintype I] [Fintype A]

abbrev Columns (A I : Type) := A ⊕ (I × Fin 2)
def join (s : A → F) (f : I → Mode → Fin 2 → F) (t : I → Mode) : Columns A I → F :=
  Sum.elim s (fun j => f j.1 (t j.1) j.2)

def volume (s : A → F) (g : I → Mode → F) (t : I → Mode) :=
  (∏ j,s j)⁻¹ * ∏ i,g i (t i)

def expense (s : A → ℕ) := ∑ j,log (s j:ℝ)

lemma prod_price (v : Place ℚ) (f : I → Fin 2 → ℚ) :
    penalty v (fun j : I × Fin 2 => f j.1 j.2) ≤ ∑ i,penalty v (f i) := by
  by_cases h : ∀ i j,v.abv (f i j)=1
  · rw [penalty_of_unit (fun j : I × Fin 2 => h j.1 j.2)]
    exact sum_nonneg fun _ _ => penalty_nonneg ..
  obtain ⟨i,hi⟩ := not_forall.mp h
  apply le_trans _ (single_le_sum (f:=fun i => penalty v (f i))
    (fun _ _ => penalty_nonneg ..) (mem_univ i))
  rw [penalty_of_nonunit hi]
  exact penalty_le ..

lemma shared_price {s : A → ℕ} (h : ∀ j,0<s j) (v : Place ℚ) :
    -arch v (expense s) ≤ log (v.abv ((∏ j,(s j:ℚ))⁻¹)) -
      penalty v (fun j => (s j:ℚ)) := by
  cases v with
  | inf v =>
    have e : penalty (.inf v) (fun j => (s j:ℚ))=0 :=
      le_antisymm (penalty_le ..) (penalty_nonneg ..)
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),e,sub_zero,real_log,
      Rat.cast_inv,Rat.cast_prod,Real.log_inv,Real.log_prod]
    · simp only [expense,Rat.cast_natCast,le_refl]
    exact fun j _ => by simpa only [Rat.cast_natCast,Nat.cast_ne_zero] using (h j).ne'
  | fin v =>
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro k; cases k)),neg_zero,
      sub_nonneg,←prod_inv_distrib,Place.abv_fin,map_prod,Real.log_prod]
    · apply (SigmaSaving.fees ..).trans
      exact sum_le_sum fun i _ => by simpa only [one_mul,one_div] using SigmaSaving.shared v (h i)
    exact fun j _ => (v.abv.pos (inv_ne_zero (Nat.cast_ne_zero.mpr (h j).ne'))).ne'

#print axioms prod_price
#print axioms shared_price
end
end SigmaDouble
