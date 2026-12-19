import SigmaRankAll

/-! Triangularity is needed only among the new prime coordinates. -/

namespace SigmaTri
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Finset SigmaRank
variable {I H F : Type} [Fintype I] [Fintype H] [Field F]
variable {r : H → F} {w x a : I → F}

lemma block [LinearOrder I] (M : Matrix (H ⊕ I) (H ⊕ I) F)
    (h : ∀ i j,M (.inl i) (.inl j)=if i=j then 1 else 0)
    (e : ∀ i j,M (.inr i) (.inl j)=0)
    (s : ∀ i j,j ≤ i → M (.inr i) (.inr j)=if i=j then w j else 0) :
    M.det=∏ j,w j := by
  have a : M.toBlocks₁₁=1 := by
    ext i j
    rw [Matrix.one_apply]
    exact h i j
  have b : M.toBlocks₂₁=0 := by ext i j;exact e i j
  have c : M.toBlocks₂₂.IsUpperTriangular := by
    intro i j u
    exact (s i j u.le).trans (ite_eq_right u.ne')
  have m := congrArg Matrix.det (Matrix.fromBlocks_toBlocks M).symm
  rw [a,b,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,
    Matrix.det_of_isUpperTriangular c] at m
  refine m.trans (prod_congr rfl ?_)
  intro i _
  exact (s i i le_rfl).trans (ite_eq_left rfl)

#print axioms block
end
end SigmaTri
