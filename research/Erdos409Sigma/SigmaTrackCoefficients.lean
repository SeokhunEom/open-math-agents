import SigmaWidePathRank

/-! Read a linear recurrence over the constant field at the level of rational samples. -/

namespace SigmaTrack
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
open SigmaWidePath (Track suffix SmallChain)
open SigmaCorrespondence (Linear Both)
open SigmaRecurrence (atStep Follows)
variable {A T : ℕ → ℕ → ℕ} {d e m n j : ℕ} {a q r b z M p k : ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v : ℤ}

def read (c : Fin (d+1) → constants l) (i : ℕ) (j : Fin (d+1)) := (c j).val.rep i

lemma read_iff (c : Fin (d+1) → constants l) (x : ℤ → ℕ → ℕ) (v : ℤ) :
    Linear c (fun i => variableAt u (x i)) v ↔
      ∀ᶠ i in u,atStep (read c i) (suffix x v i) 0 := by
  let f := fun (k : ℕ) (i : ℕ) => (x (v+k) i:ℚ)
  let y := fun (j : Fin (d+1)) => (c j).val.rep * f j.val
  have h : liftQ u (f (d+1)-∑ j,y j)=0 ↔ Linear c (fun i => variableAt u (x i)) v := by
    rw [map_sub,map_sum,sub_eq_zero,Linear]
    have a (j : Fin (d+1)) : liftQ u (y j)=(c j:U u)*variableAt u (x (v+j.val)) := by
      rw [show y j=(c j).val.rep*f j.val by rfl,map_mul]
      simp only [liftQ,mk_rep]
      rfl
    simp only [a]
    rfl
  rw [←h]
  apply Iff.trans mk_eq_zero
  simp only [Pi.sub_apply,Finset.sum_apply,y,Pi.mul_apply,sub_eq_zero,
    atStep,Nat.zero_add,read,suffix,f]

#print axioms read_iff
end
end SigmaTrack
