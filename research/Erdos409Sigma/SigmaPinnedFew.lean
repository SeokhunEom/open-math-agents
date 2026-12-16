import SigmaPinnedConflict

/-! For arbitrary prescribed shifts, a fixed four-step path permits at most two different first bases. -/

namespace SigmaPinned
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame Run Record start finish total Cubic)
open SigmaRigidPaths (Matches Rigid Seen charts invLine inverse Nonlinear)
variable {N K i j h : ℕ} {Z : ℕ → Frame} {q a : ℕ → ℕ}
variable {f : Frame} {F G : ℚ[X]} {c : ℚ}
variable {H : ℕ → ℤ}

def Offsets (K : ℕ) (H : ℕ → ℤ) (q : ℕ → ℕ) :=
  ∀ i ≤ K,(q i:ℤ)=(q 0:ℤ)+H i

theorem few (Z : ℕ → Frame) (H : ℕ → ℤ) :
    ∃ S : Finset ℕ,S.card ≤ 2 ∧ ∀ N q a,Matches N 4 Z q a →
      (∀ i ≤ 4,Odd (q i)) → Offsets 4 H q → q 0 ∈ S := by
  by_cases e : Rigid 4 Z ∧ ¬Parallel Z H
  · obtain ⟨r,u⟩ := e
    unfold Parallel at u
    push Not at u
    obtain ⟨j,t,b⟩ := u
    let P := (Z j).1-((Z 0).1+C (H j:ℚ))
    have z : P ≠ 0 := sub_ne_zero.mpr b
    have d : P.natDegree ≤ 2 := by
      apply (natDegree_sub_le _ _).trans
      refine max_le (degree (r.nonlinear _ t)).1 ((natDegree_add_le _ _).trans ?_)
      exact max_le (degree (r.nonlinear _ (by decide : 0 ≤ 4))).1 (by simp)
    refine ⟨P.roots.toFinset.image (fun x => ((Z 0).1.eval x).num.toNat),
      card_image_le.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans d)),?_⟩
    intro N q a m _ v
    let x := min (q 0) (a 0)
    have l : (Z 0).1.eval (x:ℚ)=(q 0:ℚ) := (m.1.fits _ (by decide)).1
    have w : (Z j).1.eval (x:ℚ)=(q j:ℚ) := (m.1.fits _ t).1
    refine mem_image.mpr ⟨(x:ℚ),Multiset.mem_toFinset.mpr ((mem_roots z).mpr ?_),by simp [l]⟩
    unfold P
    rw [IsRoot.def,eval_sub,w,eval_add,l,eval_C,sub_eq_zero]
    exact_mod_cast v j t
  exact ⟨∅,by simp,fun _ _ _ m o _ => False.elim (e ⟨m.2.1,excludes m o⟩)⟩

#print axioms few
end
end SigmaPinned
