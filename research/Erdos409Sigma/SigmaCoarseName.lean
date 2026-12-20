import SigmaCoarseClosed

/-! Allowing an arbitrarily small extra integer label does not enlarge the tables. -/

namespace SigmaCoarse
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}

theorem name {Y : Type} (g : ℕ → Y)
    (h : ∀ k : ℕ,0< k → ∃ (f : ℕ → ℕ → Y),Small u N plain f ∧
      ∀ᶠ i in u,∃ j : ℕ,(j+1)^k ≤ N i ∧ g i=f i j) :
    Small u N plain g := by
  intro k
  let d := (k+1)*2
  have v : 0< d := by unfold d;omega
  obtain ⟨f,e,m⟩ := h d v
  obtain ⟨B,t,b⟩ := e d
  let R n := range (Nat.nthRoot d n)
  refine ⟨fun n a => ((B n a) ×ˢ R n).image (fun x => x.1 x.2),?_,?_⟩
  · filter_upwards [t,eventually_ge_atTop 1] with n u q a
    apply le_trans (Nat.pow_le_pow_left card_image_le _)
    by_cases w : ((B n a) ×ˢ R n).card=0
    · rw [w]
      exact (Nat.pow_le_pow_left (Nat.zero_le 1) k).trans (by simpa using q)
    apply le_trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero w) (Nat.le_succ k))
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [←pow_mul,card_product,show (R n).card=Nat.nthRoot d n from card_range _,mul_pow,
      sq n]
    exact Nat.mul_le_mul (u a) (Nat.pow_nthRoot_le (.inl v.ne'))
  filter_upwards [m,b] with i a t
  obtain ⟨j,r,e⟩ := a
  exact mem_image.mpr ⟨(f i,j),mem_product.mpr ⟨t,mem_range.mpr
    ((Nat.le_nthRoot_iff v.ne').mpr r)⟩,e.symm⟩

#print axioms name
end
end SigmaCoarse
