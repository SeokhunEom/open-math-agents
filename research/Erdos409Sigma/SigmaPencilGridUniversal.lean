import SigmaPencilGridMinor

/-! Simultaneous dependence gives a single polynomial identity with nonzero coefficient vector. -/

namespace SigmaPencilGrid
noncomputable section
open Filter Finset Module MvPolynomial
open scoped Classical
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
variable {T I J : Type} [Fintype I] [DecidableEq I]

theorem universal [CharZero K] [CharZero L] (p : I → MvPolynomial T L)
    (h : ∀ n : T → ℕ, ¬LinearIndependent K (fun i => MvPolynomial.eval (castPoint L n) (p i))) :
    ∃ b : I → MvPolynomial T K,b≠0 ∧ ∑ j,(b j).map (algebraMap K L)*p j=0 := by
  obtain ⟨b,v,e⟩ := common (fun (g : L →ₗ[K] K) i => test g (p i)) (minor p h)
  refine ⟨b,v,grid _ ?_⟩
  intro n
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro g
  simp only [map_sum,map_mul,eval_scalar,←Algebra.smul_def,map_smul,smul_eq_mul]
  simpa only [map_sum,map_mul,test_eval,map_zero] using congrArg (MvPolynomial.eval (castPoint K n)) (e g)

#print axioms universal
end
end SigmaPencilGrid
