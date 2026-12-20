import SigmaBoxCover

/-! Combine the local planes over all admissible polynomial and prime labels. -/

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

variable [Fintype I] {C D : ℕ}

lemma union (a : 1< root g₀ k n) (b : 2*limit g₀ k 5≤ root g₀ k n)
    (e : C≤ root g₀ k n) (W : Finset (Label g₀)) (h : W.card*(C^g₀*D^Fintype.card I)≤ root g₀ k n) :
    ∃ S : Finset (Plane I),SigmaLinear.SmallCover (limit g₀ k 5) k n S ∧
      ∀ w∈W,Valid g₀ k C D n w → ∀ x : I → ℤ,Box (n^5) x → GoodAt w.1 w.2 x →
        ∃ V∈S,rational x∈V := by
  let A := W.filter (Valid g₀ k C D n)
  choose! S m y z using fun w v => one (I:=I) (C:=C) (D:=D) a b w v
  refine ⟨A.biUnion S,⟨?_,?_⟩,?_⟩
  · have g : (A.biUnion S).card ≤ W.card*(C^g₀*D^Fintype.card I)*root g₀ k n^g₀ := by
      rw [mul_assoc]
      apply (card_biUnion_le_card_mul A S _ (fun i s => m i (mem_filter.mp s).2)).trans
      exact Nat.mul_le_mul_right _ (card_filter_le ..)
    exact (Nat.pow_le_pow_left g _).trans (allowance g₀ k n rfl a h).1
  · intro V s
    obtain ⟨w,r,t⟩ := mem_biUnion.mp s
    obtain ⟨d,p,l,v,q⟩ := y w (mem_filter.mp r).2 V t
    exact ⟨d,p,l,(Nat.pow_le_pow_left v _).trans (allowance g₀ k n rfl a e).2,q⟩
  intro w s v x c g
  obtain ⟨V,r,t⟩ := z w v x c g
  exact ⟨V,mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨s,v⟩,r⟩,t⟩

#print axioms union
end
end SigmaBox
