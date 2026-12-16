import SigmaOrderedReading

/-! Any sequence of observations at a fixed number of transitions belongs to the algebraic hull of the selected positions. -/

namespace SigmaOrdered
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
open SigmaUltralog (Z N)
open SigmaRank (Run Tag Difference readAt)
open SigmaSaving (starts first initial input output atStep)
variable {I : Type} {D₀ h m : ℕ} {u : Ultrafilter ℕ} {M B : ℕ → ℕ} {q a : ℕ → I → ℕ → ℕ}
variable [Fintype I] [LinearOrder I] {W : Set (Index Unit I (SigmaSaving.Steps I m))}

lemma stable {T : Type} [Finite T] (u : Ultrafilter ℕ) (x : ℕ → T) :
    ∃ t,∀ᶠ n in u,x n = t := by
  by_contra e
  have b : ∀ t,∀ᶠ n in u,¬ x n = t := by
    intro t
    rw [← Ultrafilter.frequently_iff_eventually,←not_eventually]
    exact fun h => e ⟨t,h⟩
  obtain ⟨n,w⟩ := (eventually_all.mpr b).exists
  exact w (x n) rfl

lemma value (r : ∀ n i,Run m (M n) (q n i) (a n i))
    (w : W = keep (read (anchorField (N u B)) (Z u (starts q a)) (Z u (input m q))))
    (i : I) (t : Tag m) :
    liftQ u (fun n => (readAt (q n i) (a n i) t:ℚ)) ∈
      Hull (chosen u B (starts q a) (input m q) W) := by
  have v (j : Fin m) := contains w (step (atStep i j))
  have b (j : Fin m) := cofactors w (SigmaSaving.row_flow u r) (atStep i j)
  cases t with
  | zero =>
    simp only [readAt,Nat.cast_zero]
    rw [show (fun _ : ℕ => (0:ℚ)) = 0 from rfl,map_zero]
    exact zero_mem _
  | base j => exact v j
  | cofactor j => exact b j
  | entry j =>
    change N u (fun n => a n i j * q n i j^2) ∈ _
    rw [SigmaRank.eval_state]
    exact mul_mem (b j) (pow_mem (v j) 2)

lemma reading (r : ∀ n i,Run m (M n) (q n i) (a n i))
    (w : W = keep (read (anchorField (N u B)) (Z u (starts q a)) (Z u (input m q))))
    (i : I) (t : ℕ → Tags D₀ m) (j : Fin (D₀+1)) :
    liftQ u (fun n => observe (q n i) (a n i) (t n) j) ∈
      Hull (chosen u B (starts q a) (input m q) W) := by
  obtain ⟨s,l⟩ := stable u t
  have k : liftQ u (fun n => observe (q n i) (a n i) (t n) j) =
      liftQ u (fun n => observe (q n i) (a n i) s j) := by
    apply mk_eq_mk.mpr
    filter_upwards [l] with n b
    rw [b]
  rw [k]
  have z := sub_mem (value r w i (s j).1) (value r w i (s j).2)
  rw [←map_sub] at z
  exact z

#print axioms stable
#print axioms value
#print axioms reading
end
end SigmaOrdered
