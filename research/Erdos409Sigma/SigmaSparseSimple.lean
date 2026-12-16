import SigmaSparseCoefficients

/-! A uniform derivative of a local equation vanishes simply. The nonzero slope is bounded by a fixed power of the level. -/

namespace SigmaLabels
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
open SigmaStrip (Weights)
open SigmaLinear (Box Family spec value slope)
open SigmaMoving (Sizes family params budget Parameters)
open SigmaGenericPair (atPoint)
variable {u : Ultrafilter ℕ} {N x y : ℕ → ℕ}
variable {c : ℕ → Tag} {n d : ℕ}

structure Chart (u : Ultrafilter ℕ) (N : ℕ → ℕ) (c : ℕ → Tag) (x y : ℕ → ℕ) where
  d : ℕ
  P : Family d
  W : Tag → ℤ → Fin d → ℤ
  param : ∀ j,Parameters (W j)
  k : ℕ
  simple : ∀ᶠ i in u,value P (W (c i) (x i)) (y i)=0 ∧
    0 < (slope P (W (c i) (x i)) (y i)).natAbs ∧ (slope P (W (c i) (x i)) (y i)).natAbs≤N i^k

theorem chart (l : Tendsto N u atTop) (t : ∀ i,(c i).1=N i)
    (a : Few u N c) (v : ¬Few u N x) (g : ∀ᶠ i in u,Sizes (N i) 2 (x i,y i)) (r : On u c x y) :
    Nonempty (Chart u N c x y) := by
  obtain ⟨n,W,w,h⟩ := equation l t a v g r
  obtain ⟨A,f⟩ := SigmaLinear.derivatives (family n)
  obtain ⟨k,z⟩ := SigmaLinear.slope_cost A
  have e : ∀ᶠ i in u,∃ P : A,SigmaLinear.Simple P.val (W (c i) (x i)) (y i) := by
    filter_upwards [h] with i b
    obtain ⟨P,p,q⟩ := f _ _ b.2.1 b.2.2
    exact ⟨⟨P,p⟩,q⟩
  obtain ⟨P,s⟩ := Ultrafilter.eventually_exists_iff.mp e
  let L := max (budget n+42*n+1) 2
  refine ⟨n,P.val,W,w,L*k,?_⟩
  filter_upwards [g,h,s,l.eventually (eventually_gt_atTop 1)] with i q p b t'
  refine ⟨b.1,Int.natAbs_pos.mpr b.2,?_⟩
  rw [pow_mul]
  apply z P.property (Nat.one_lt_pow (by unfold L;omega) t')
  · intro j
    exact (p.1 j).trans (by exact_mod_cast Nat.pow_le_pow_right (Nat.zero_lt_of_lt t') (le_max_left _ _))
  simpa using Int.ofNat_le.mpr (q.2.trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt t') (le_max_right _ _)))

#print axioms chart
end
end SigmaLabels
