import SigmaJetsStable
import SigmaJetsMix

/-! One univariate system separates a finite family over relatively algebraically closed constants. -/

namespace SigmaJets
noncomputable section
open Filter Finset Module OAI.NumberTheory.Transcendence.Fields
open scoped Classical
variable {L : Type} [Field L] [CharZero L] {K : Subfield L} {I : Type} [Fintype I]
variable {z : I → L} {x y : L} {n m : ℕ}

theorem ascent (h : Closed K) (r : LinearIndependent K z) :
    ∃ F : System K,∃ n,F.nulls z n=⊥ := by
  obtain ⟨F,n,s⟩ := optimal z K
  refine ⟨F,n,inject h r F ?_⟩
  intro a g D j hj
  have b := Nat.succ_pos n
  let G := mix (flow D) F b
  let k := n+1+j
  have e : G.nulls z k=F.nulls z n := by
    apply s
    intro y p i hi
    have v := p i (show i≤k by unfold k;omega)
    simpa only [G,first D F b (Nat.lt_succ_of_le hi)] using v
  have t : F.nulls z k=F.nulls z n := s _ _ (by
    intro y p i hi
    exact p i (by unfold k;omega))
  have w : a∈G.nulls z k := e.symm ▸ g
  have u : a∈F.nulls z k := t.symm ▸ g
  have v := w k le_rfl
  simp only [k,G,shifted D F b (Nat.lt_succ_of_le hj),mul_add,sum_add_distrib] at v
  rw [u k le_rfl,add_zero] at v
  exact v

#print axioms ascent
end
end SigmaJets
