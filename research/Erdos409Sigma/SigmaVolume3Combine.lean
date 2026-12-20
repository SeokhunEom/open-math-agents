import SigmaThirdRatio

/-! Combine arbitrary finite menus of logarithmic Jacobians in three variables. -/

namespace SigmaVolume3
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
variable {J : Type} {c : ℕ → J} {k K d : ℕ} {a : ℕ → Fin 3 → ℕ}

variable {F I A B : Type} [Field F] [Fintype I] [Fintype A]
open SigmaDouble (expense shared_price)

abbrev Columns (A I : Type) := A ⊕ (I × Fin 3)
def join (s : A → F) (f : I → B → Fin 3 → F) (t : I → B) : Columns A I → F :=
  Sum.elim s (fun j => f j.1 (t j.1) j.2)

def volume (s : A → F) (g : I → B → F) (t : I → B) :=
  (∏ j,s j)⁻¹ * ∏ i,g i (t i)

lemma prod_price (v : Place ℚ) (f : I → Fin 3 → ℚ) :
    penalty v (fun j : I × Fin 3 => f j.1 j.2) ≤ ∑ i,penalty v (f i) := by
  by_cases h : ∀ i j,v.abv (f i j)=1
  · rw [penalty_of_unit (fun j : I × Fin 3 => h j.1 j.2)]
    exact sum_nonneg fun _ _ => penalty_nonneg ..
  obtain ⟨i,hi⟩ := not_forall.mp h
  apply le_trans _ (single_le_sum (f:=fun i => penalty v (f i))
    (fun _ _ => penalty_nonneg ..) (mem_univ i))
  rw [penalty_of_nonunit hi]
  exact penalty_le ..

lemma combine {s : A → ℕ} (hs : ∀ j,0<s j)
    (f : I → B → Fin 3 → ℚ) (g : I → B → ℚ) (p : I → Place ℚ → ℝ)
    (ng : ∀ i t,g i t ≠ 0)
    (h : ∀ i v,∃ t,p i v ≤ log (v.abv (g i t)) - penalty v (f i t)) (v : Place ℚ) :
    ∃ t,(∑ i,p i v) - arch v (expense s) ≤
      log (v.abv (volume (fun j => (s j:ℚ)) g t)) -
        penalty v (join (fun j => (s j:ℚ)) f t) := by
  choose t e using fun i => h i v
  have hp := shared_price hs v
  have a := sum_le_sum (s:=univ) (fun i _ => e i)
  rw [sum_sub_distrib] at a
  let Y := fun i => f i (t i)
  have q := (SigmaNear.split_price v (fun j => (s j:ℚ)) (fun j : I × Fin 3 => Y j.1 j.2)).trans
    (add_le_add le_rfl (prod_price v Y))
  have u : v.abv (∏ j,(s j:ℚ))⁻¹ ≠ 0 := (v.abv.pos (inv_ne_zero (prod_ne_zero_iff.mpr
    (fun j _ => (Nat.cast_ne_zero (R:=ℚ)).mpr (hs j).ne')))).ne'
  have r : v.abv (∏ i,g i (t i)) ≠ 0 := (v.abv.pos (prod_ne_zero_iff.mpr (fun i _ => ng i (t i)))).ne'
  refine ⟨t,?_⟩
  rw [volume,map_mul,Real.log_mul u r,map_prod v.abv (fun i => g i (t i)),
    Real.log_prod (fun i _ => (v.abv.pos (ng i (t i))).ne')]
  unfold join
  unfold Y at q
  linarith only [hp,a,q]

#print axioms prod_price
#print axioms combine
end
end SigmaVolume3
