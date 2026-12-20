import SigmaJetsUnivariate

/-! Finite Taylor coefficients recover arbitrary rows after extending scalars. -/

namespace SigmaJets
noncomputable section
open Filter Finset Module OAI.NumberTheory.Transcendence.Fields
open scoped Classical
variable {L : Type} [Field L] [CharZero L] {K : Subfield L} {I : Type} [Fintype I]
variable {z : I → L} {x y : L} {n m : ℕ}

theorem inverse (h : Closed K) (r : LinearIndependent K z) :
    ∃ F : System K,∃ n : ℕ,∃ B : I → Fin (n+1) → L,∀ (a : I → L) i,
      ∑ j,B i j * (∑ k,a k*F.eval j.val (z k))=a i := by
  obtain ⟨F,n,p⟩ := ascent h r
  let T : (I → L) →ₗ[L] (Fin (n+1) → L) :=
    { toFun := fun a j => ∑ i,a i * F.eval j.val (z i)
      map_add' := by
        intro a b
        ext
        simp only [Pi.add_apply,add_mul,sum_add_distrib]
      map_smul' := by
        intro x a
        ext
        simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum,RingHom.id_apply] }
  have t : LinearMap.ker T=⊥ := by
    apply eq_bot_iff.mpr
    intro a g
    rw [←p]
    intro k b
    exact congrFun (LinearMap.mem_ker.mp g) ⟨k,Nat.lt_succ_of_le b⟩
  obtain ⟨S,e⟩ := T.exists_leftInverse_of_injective t
  refine ⟨F,n,LinearMap.toMatrix' S,fun a i => ?_⟩
  have q : S (T a)=a := DFunLike.congr_fun e a
  rw [←LinearMap.toMatrix'_mulVec] at q
  exact congrFun q i

#print axioms inverse
end
end SigmaJets
