import SigmaProjectionIntercept

/-! Evaluate the putative relation at the independent copies with common intercepts. -/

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

def layer (k : I) (x : Bool → L) (f : I → L) (u : I × Tile m) : MvPolynomial (Slopes k) L :=
  C (f u.1) * (plane k x f true^fst u.2 * plane k x f false^snd u.2)

omit [CharZero E] [Fintype I] [DecidableEq I] in
lemma eval_map (v : L →ₐ[K] E) (p : MvPolynomial (Slopes k) K) (w : Slopes k → E) :
    eval₂Hom v.toRingHom w (p.map (algebraMap K L))=MvPolynomial.aeval w p := by
  induction p using MvPolynomial.induction_on <;> simp_all

omit [CharZero E] in
lemma specialize (w : Interpolate (evaluate φ f x) s) (e : f k=1)
    (b : I × Tile m → MvPolynomial (Slopes k) K)
    (h : ∑ j,(b j).map (algebraMap K L)*layer k x f j=0) (i : I) :
    ∑ j,φ i (f j)*(∑ r,MvPolynomial.aeval (slopes s k) (b (j,r))*mon (offset s k) r)=0 := by
  have g := congrArg (eval₂Hom (φ i).toRingHom (slopes s k)) h
  rw [map_sum,map_zero,Fintype.sum_prod_type] at g
  refine Eq.trans (sum_congr rfl fun j _ => ?_) g
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  rw [map_mul,eval_map,layer,map_mul,map_mul,map_pow,map_pow,eval₂Hom_C,
    common_point w e,common_point w e]
  change φ i (f j)*(_*_)=_*(φ i (f j)*mon (offset s k) t)
  exact mul_left_comm _ _ _

#print axioms eval_map
#print axioms specialize
end
end SigmaProjection
