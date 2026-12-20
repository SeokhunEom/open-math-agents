import SigmaBoxConstraint

/-! Choose a prime on a short list at the scale determined by the number of generators. -/

namespace SigmaBox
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
open SigmaTables (Broad constants plain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {d k m n : ℕ} {z : Fin d → ℕ → ℕ} {r x y p : ℕ → ℕ} {f g : ℕ → Param d} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaLinear (Plane Batch Box GoodAt Works limit degreeSum rootIndex heightIndex index_pos allowance rational)
variable {R S : ℕ → ℕ → Prop} {d₀ : ℕ} {w : ℕ → I → ℕ} {c₀ : I → ℕ → Prop}
variable {g₀ : ℕ}

def root (g₀ k n : ℕ) := Nat.nthRoot (rootIndex g₀ k) n

lemma top (g₀ k : ℕ) : Tendsto (root g₀ k) atTop atTop :=
  tendsto_atTop.2 fun m =>
    (eventually_ge_atTop (m^rootIndex g₀ k)).mono fun _ h =>
      (Nat.le_nthRoot_iff (index_pos g₀ k).ne').mpr h

lemma prime (l : Tendsto N u atTop) (g₀ k : ℕ) {f : ℕ → ℕ → Prop} (x : Constraint u N f) :
    ∃ p : ℕ → ℕ,Small u N plain p ∧ ∃ C : ℕ,∀ᶠ i in u,
      (p i).Prime ∧ root g₀ k (N i)< p i ∧ p i≤ C*root g₀ k (N i) ∧ f i (p i) := by
  obtain ⟨d,g⟩ := x
  let r := heightIndex g₀ k d
  choose! V w using fun n (h : 0< root g₀ k n) => SigmaLinear.batch (r+1) h
  have m : ∀ᶠ i in u,∃ p∈V (N i),f i p := by
    filter_upwards [g,(top g₀ k |>.comp l).eventually (eventually_gt_atTop 1)] with i a b
    obtain ⟨n,t,y,j⟩ := a
    obtain ⟨p,s,e⟩ := SigmaLinear.avoid (w (N i) (by exact Nat.lt_trans one_pos b))
      b t (y.trans (SigmaLinear.scale g₀ k d (N i) rfl b))
    exact ⟨p,s,j p e⟩
  choose! p a b using fun i (e : ∃ p∈V (N i),f i p) => e
  refine ⟨p,?_,2^(r+1),?_⟩
  · intro h
    refine ⟨fun n _ => V n,?_,m.mono a⟩
    filter_upwards [(top g₀ k).eventually (eventually_gt_atTop 0),eventually_ge_atTop ((r+1)^h)]
      with n e z _
    rwa [(w n e).1]
  filter_upwards [m,(top g₀ k |>.comp l).eventually (eventually_gt_atTop 0)] with i h q
  exact ⟨((w _ q).2 _ (a i h)).1,((w _ q).2 _ (a i h)).2.1,
    ((w _ q).2 _ (a i h)).2.2,b i h⟩

#print axioms top
#print axioms prime
end
end SigmaBox
