import SigmaProjectionAugment

/-! Differentiating the interpolation residual gives the row of the coefficient differential. -/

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

def residual (s : Bool × I → E) (j : Bool) : (I ⊕ Bool → E) →ₗ[E] E where
  toFun v := v (.inr j)-∑ t,v (.inl t)*s (j,t)
  map_add' v w := by simp only [Pi.add_apply,add_mul,sum_add_distrib];ring
  map_smul' a v := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub,mul_sum,mul_assoc]

omit [CharZero E] [DecidableEq I] in
lemma vanish (e : Interpolate W s) (j : Bool) (i : I) : residual s j (W i)=0 :=
  sub_eq_zero.mpr (e i j)

omit [CharZero E] [DecidableEq I] in
lemma variation (e : Interpolate W s) (D : Derivation K E E) (j : Bool) (i : I) :
    residual s j (D ∘ W i)=∑ t,W i (.inl t)*D (s (j,t)) := by
  change D _ - ∑ t,D (W i (.inl t))*s (j,t)=_
  rw [e i j,map_sum]
  simp only [Derivation.leibniz,smul_eq_mul,sum_add_distrib,add_sub_assoc]
  simp only [mul_comm (s _),sub_self,add_zero]

#print axioms vanish
#print axioms variation
end
end SigmaProjection
