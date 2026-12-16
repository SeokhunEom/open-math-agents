import SigmaRecurrenceMask

/-! A collision of subset sums sampled at stride s produces a short polynomial relation in the operator raised to s. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}

lemma stride_eval (T : Module.End ℚ V) (P : ℤ[X]) (s : ℕ) :
    aeval T (stride P s) = aeval (T^s) (P.map (algebraMap ℤ ℚ)) := by
  rw [stride,aeval_comp,aeval_X_pow]

lemma mask_eval (T : Module.End ℚ V) (s : ℕ) (S : Finset ℕ) (v : V) :
    aeval T (stride (mask S) s) v = ∑ i ∈ S,(T^(s*i)) v := by
  rw [stride_eval,mask,Polynomial.map_sum,_root_.map_sum,LinearMap.sum_apply]
  simp only [Polynomial.map_pow,Polynomial.map_X,aeval_X_pow,pow_mul]

lemma relation (T : Module.End ℚ V) (s : ℕ) {S R : Finset ℕ} (w : S≠R)
    (e : ∑ i ∈ S,(T^(s*i)) v = ∑ i ∈ R,(T^(s*i)) v) :
    ∃ P : ℤ[X],Short P ∧ aeval T (stride P s) v=0 := by
  rw [←mask_eval,←mask_eval] at e
  have r : aeval T (stride (mask S-mask R) s) v=0 := by
    rw [stride_eval,Polynomial.map_sub,_root_.map_sub,LinearMap.sub_apply,
      ←stride_eval,←stride_eval,e,sub_self]
  rcases choose_sign w with g|g
  · exact ⟨_,g,r⟩
  refine ⟨_,g,?_⟩
  rw [stride_eval,Polynomial.map_neg,_root_.map_neg,LinearMap.neg_apply,←stride_eval,r,neg_zero]

#print axioms stride_eval
#print axioms mask_eval
#print axioms relation
end
end SigmaRecurrence
