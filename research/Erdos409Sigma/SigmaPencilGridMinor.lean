import SigmaPencilGridTest

/-! Linear dependence on every integer grid point forces all tested minors to vanish. -/

namespace SigmaPencilGrid
noncomputable section
open Filter Finset Module MvPolynomial
open scoped Classical
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
variable {T I J : Type} [Fintype I] [DecidableEq I]

lemma grid [CharZero K] (p : MvPolynomial T K)
    (h : ∀ n : T → ℕ,MvPolynomial.eval (castPoint K n) p=0) : p=0 := by
  apply MvPolynomial.funext_set (fun _ => Set.range (fun k : ℕ => (k : K)))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
  intro w a
  choose s hs using fun b => a b (Set.mem_univ b)
  have e : w=castPoint K s := funext fun b => (hs b).symm
  rw [map_zero,e,h]

theorem minor [CharZero K] (p : I → MvPolynomial T L)
    (h : ∀ n : T → ℕ, ¬LinearIndependent K (fun i => MvPolynomial.eval (castPoint L n) (p i)))
    (g : I → L →ₗ[K] K) :
    (Matrix.of fun i j => test (g i) (p j)).det=0 := by
  apply grid
  intro n
  rw [RingHom.map_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  have k := h n
  rw [Fintype.linearIndependent_iff] at k
  push Not at k
  obtain ⟨b,e,i,v⟩ := k
  refine ⟨b,fun z => v (by rw [z];rfl),?_⟩
  ext j
  have t := congrArg (g j) e
  simpa only [Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,
    test_eval,map_sum,map_smul,smul_eq_mul,mul_comm,map_zero,Pi.zero_apply] using t

#print axioms grid
#print axioms minor
end
end SigmaPencilGrid
