import SigmaCertificatesIndex

/-! A polynomial certificate with controlled slope and a subpower list of choices. -/

namespace SigmaCertificates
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
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}

lemma size {t : ℕ → ℤ} (h : integral u t∈small (rate_top l)) :
    ∃ k : ℕ,∀ᶠ i in u,(t i).natAbs ≤ N i^k := by
  rw [integral_def] at h
  obtain ⟨C,w⟩ := mk_mem_bddHeight.mp h
  obtain ⟨k,m⟩ := exists_nat_gt C
  refine ⟨k,?_⟩
  filter_upwards [w,l.eventually (eventually_gt_atTop 0)] with i v y
  have r : 0≤log (N i) := Real.log_nonneg (by exact_mod_cast y)
  have f : height (t i:ℚ) ≤ k*log (N i) := v.trans (mul_le_mul_of_nonneg_right m.le r)
  have b := SigmaOrbit.integer_bound y f
  rwa [←Int.ofNat_le,Nat.cast_natAbs]

structure Chart (u : Ultrafilter ℕ) (N a q x : ℕ → ℕ) where
  P : ℕ → Family 2
  few : Small u N plain P
  k : ℕ
  d : ℕ
  degree : ∀ i,(P i).natDegree≤d
  point : ∀ᶠ i in u,value (P i) (args a q i) (x i)=0 ∧
    0 < (SigmaLinear.slope (P i) (args a q i) (x i)).natAbs ∧
    (SigmaLinear.slope (P i) (args a q i) (x i)).natAbs ≤ N i^k

theorem chart (m : variableAt u a∈small (rate_top l))
    (n : variableAt u q∈small (rate_top l)) (h : variableAt u x∈small (rate_top l))
    (s : variableAt u x∈SigmaSharp.belongs l a q) :
    Nonempty (Chart u N a q x) := by
  obtain ⟨P,f,e,b,j⟩ := simple m n h s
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
end SigmaCertificates
