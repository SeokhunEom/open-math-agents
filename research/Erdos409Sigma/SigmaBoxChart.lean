import SigmaBoxIndex

/-! An integral algebraic coordinate has a simple equation with few possible coefficient lists. -/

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

lemma size {t : ℕ → ℤ} (h : integral u t∈small (rate_top l)) :
    ∃ k : ℕ,∀ᶠ i in u,(t i).natAbs ≤ N i^k := by
  rw [integral_def] at h
  obtain ⟨C,w⟩ := mk_mem_bddHeight.mp h
  obtain ⟨k,m⟩ := exists_nat_gt C
  refine ⟨k,?_⟩
  filter_upwards [w,l.eventually (eventually_gt_atTop 0)] with i v y
  have r : 0≤ log (N i) := Real.log_nonneg (by exact_mod_cast y)
  have f : height (t i:ℚ) ≤ k*log (N i) := v.trans (mul_le_mul_of_nonneg_right m.le r)
  have b := SigmaOrbit.integer_bound y f
  rwa [←Int.ofNat_le,Nat.cast_natAbs]

structure Chart (u : Ultrafilter ℕ) (N : ℕ → ℕ) (z : Fin d → ℕ → ℕ) (x : ℕ → ℕ) where
  P : ℕ → Family d
  few : Small u N plain P
  k : ℕ
  deg : ℕ
  degree : ∀ i,(P i).natDegree≤ deg
  point : ∀ᶠ i in u,value (P i) (args z i) (x i)=0 ∧
    0 < (SigmaLinear.slope (P i) (args z i) (x i)).natAbs ∧
    (SigmaLinear.slope (P i) (args z i) (x i)).natAbs ≤ N i^k

theorem chart (m : ∀ j,variableAt u (z j)∈small (rate_top l)) (h : variableAt u x∈small (rate_top l))
    (s : variableAt u x∈(BasisField l z).acl) :
    Nonempty (Chart u N z x) := by
  obtain ⟨P,f,e,b,j⟩ := simple m h s
  rw [←input x,←convert_eval] at e
  rw [←input x,←convert_slope] at b j
  obtain ⟨k,t⟩ := size (l:=l) j
  refine ⟨⟨row P,f.small,k,P.natDegree,fun _ => natDegree_map_le,?_⟩⟩
  rw [integral_def] at e b
  filter_upwards [mk_eq_zero.mp e,mk_ne_zero.mp b,t] with i p v z
  exact ⟨Int.cast_eq_zero.mp p,Int.natAbs_pos.mpr (fun w => v (by rw [w,Int.cast_zero])),z⟩

#print axioms size
#print axioms chart
end
end SigmaBox
