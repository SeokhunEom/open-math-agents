import SigmaProjectionFree

/-! Two projected coordinates that are constant on the independent samples. -/

namespace SigmaProjection
noncomputable section
open Filter Finset IntermediateField Module OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open scoped Classical
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
variable {I J B : Type} {x : Bool → L} {v : J → L}
variable [CharZero E] {φ : I → L →ₐ[K] E} {G : IntermediateField K E}
variable [Fintype I] [DecidableEq I] {f : I → L}

variable {D : I → Bool → Derivation K E E} {s t : Bool × I → E}
variable {W : I → I ⊕ Bool → E}
open MvPolynomial SigmaPencilGrid
open SigmaSurfaceDegree (Tile Index fst snd)
variable {m : ℕ} {k : I}

def plane (k : I) (x : Bool → L) (f : I → L) (b : Bool) : MvPolynomial (Slopes k) L :=
  C (x b)+∑ j : {j : I // j≠k},C (f j.val)*X (b,j)

omit [CharZero E] in
lemma common_point (w : Interpolate (evaluate φ f x) s) (e : f k=1) (i : I) (b : Bool) :
    eval₂Hom (φ i).toRingHom (slopes s k) (plane k x f b)=offset s k b := by
  have t : φ i (x b)=∑ j,φ i (f j)*s (b,j) := w i b
  rw [←add_sum_erase _ _ (mem_univ k),e,map_one,one_mul] at t
  rw [sum_subtype (p:=fun j => j≠k) _ (by simp)] at t
  simp only [plane,map_add,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',AlgHom.toRingHom_eq_coe,
    slopes,mul_neg,sum_neg_distrib,offset]
  change φ i (x b)+ -∑ j : {j : I // j≠k},φ i (f j.val)*s (b,j) = s (b,k)
  rw [t,add_neg_cancel_right]

lemma natural (k : I) (x : Bool → L) (f : I → L) (b : Bool) (n : Slopes k → ℕ) :
    MvPolynomial.eval (castPoint L n) (plane k x f b)=
      x b+∑ j : {j : I // j≠k},f j.val*(n (b,j):L) := by
  simp [plane,castPoint]

#print axioms common_point
#print axioms natural
end
end SigmaProjection
