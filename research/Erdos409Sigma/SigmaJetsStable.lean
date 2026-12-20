import SigmaJetsKernel
import SigmaJetsSeparate

/-! Testing the first derivatives of every coefficient suffices for separation. -/

namespace SigmaJets
noncomputable section
open Filter Finset Module OAI.NumberTheory.Transcendence.Fields
open scoped Classical
variable {L : Type} [Field L] [CharZero L] {K : Subfield L} {I : Type} [Fintype I]
variable {z : I → L} {x y : L} {n m : ℕ}

theorem inject (h : Closed K) (r : LinearIndependent K z) (F : System K)
    (s : ∀ a ∈ F.nulls z n,∀ D : Derivation K L L,∀ j≤n,∑ i,a i*D (F.eval j (z i))=0) :
    F.nulls z n=⊥ := by
  let V := fun y : I → L => ∀ a ∈ F.nulls z n,∑ i,a i*y i=0
  have st (D : Derivation K L L) (a : I → L) (g : a∈F.nulls z n) :
      (fun i => D (a i))∈F.nulls z n := by
    intro j hj
    have w := congrArg D (g j hj)
    simp only [map_sum,Derivation.leibniz,smul_eq_mul,sum_add_distrib,
      s a g D j hj,zero_add,map_zero] at w
    exact (sum_congr rfl fun i _ => mul_comm _ _).trans w
  have m : V z := by
    intro a g
    simpa only [F.start] using (g 0 (Nat.zero_le n))
  have d (D : Derivation K L L) (y) (e : V y) : V (fun i => D (y i)) := by
    intro a g
    have w := congrArg D (e a g)
    rw [map_sum,map_zero] at w
    simp only [Derivation.leibniz,smul_eq_mul,sum_add_distrib] at w
    have q : ∑ i,y i*D (a i)=0 :=
      (sum_congr rfl (fun i _ => mul_comm _ _)).trans (e _ (st D a g))
    rwa [q,add_zero] at w
  apply eq_bot_iff.mpr
  intro a g
  exact separate h r V m d a (fun y e => e a g)

#print axioms inject
end
end SigmaJets
