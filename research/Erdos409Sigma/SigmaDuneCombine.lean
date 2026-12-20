import SigmaDuneChoice

/-! Combine an arbitrary finite menu of two-coordinate tests, accounting once for shared parameters. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)
variable {J I A : Type} {a q r M n k K d w : ℕ} {v : Place ℚ}
variable {p b : Place ℚ → ℝ} {ε C B : ℝ}
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {h : ℕ → Place ℚ → ℝ}
open SigmaRank (ld)
open SigmaIncline (Admits)
variable {f g : J → ℚ} {F : Type} [Field F]
open SigmaGenericPair (variableAt)
variable {T Q : ℕ → ℕ} {Y Z : J → U u}
open SigmaSum
open SigmaDouble (Columns prod_price shared_price expense area by_pairs vars along)
open SigmaVolumeModel SigmaRelativeBudget
variable [Fintype A] [Fintype I]

def join (s : A → F) (f : I → J → Fin 2 → F) (t : I → J) : Columns A I → F :=
  Sum.elim s (fun j => f j.1 (t j.1) j.2)

def volume (s : A → F) (g : I → J → F) (t : I → J) :=
  (∏ j,s j)⁻¹ * ∏ i,g i (t i)

lemma combine {s : A → ℕ} (hs : ∀ j,0< s j)
    (f : I → J → Fin 2 → ℚ) (g : I → J → ℚ) (p : I → Place ℚ → ℝ)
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
  have q := (SigmaNear.split_price v (fun j => (s j:ℚ)) (fun j : I × Fin 2 => Y j.1 j.2)).trans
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

#print axioms join
#print axioms volume
#print axioms combine
end
end SigmaDune
