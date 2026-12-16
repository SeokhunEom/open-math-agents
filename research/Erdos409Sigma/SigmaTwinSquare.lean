import SigmaTwinStep

/-! In characteristic two, the pair of equations allows a single square-zero direction. -/

namespace SigmaTwin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R S : Type} [CommRing R] [CommRing S]
variable {L M U m n w x y : R}

lemma square_D (e : (2:R)=0) (a : w^4=0) : D w = w^2+1 := by
  unfold D phi
  linear_combination a + (w^3+w^2+w)*e

lemma zero_D (e : (2:R)=0) (a : w^2=0) : D w = 1 := by
  have h : w^4=0 := by rw [show 4=2*2 by decide,pow_mul,a];norm_num
  rw [square_D e h,a,zero_add]

lemma lead_zero (e : (2:R)=0) (p : Step L M 1 w x)
    (a : w^2=0) (b : x^2=0) : L=0 ∧ M=0 := by
  have l := p.linear
  simp only [slopeOut,slopeIn,e,neg_zero,zero_mul,zero_add,zero_sub,zero_D e a,zero_D e b,
    one_pow,one_mul,mul_one] at l
  have h : L=0 := by linear_combination l
  exact ⟨h, by simpa [p.lead] using h⟩

lemma step_left (e : (2:R)=0) (p : Step 0 0 1 w x)
    (a : w^2=0) (b : x^2=0) : w=0 := by
  have h : x^3=0 := by rw [pow_succ,b,zero_mul]
  have k := p.const
  have f : (3:R)=1 := by linear_combination e
  simp only [constOut,constIn,f,h,zero_mul,one_pow,zero_D e a,zero_D e b,one_mul,mul_one] at k
  linear_combination -k-a

lemma square_step (e : (2:R)=0) (p : Step L M 1 w x) (q : Step M U 1 x y)
    (a : w^2=0) (b : x^2=0) (c : y^4=0) :
    L=0 ∧ M=0 ∧ U=0 ∧ w=0 ∧ x=0 ∧ y^2=0 := by
  obtain ⟨rfl,rfl⟩ := lead_zero e p a b
  have u : U=0 := by simpa using q.lead.symm
  subst U
  have h := q.linear
  simp only [slopeOut,slopeIn,e,neg_zero,zero_mul,zero_add,zero_sub,square_D e c,zero_D e b,
    one_pow,one_mul,mul_one] at h
  have l : y^2=0 := by linear_combination -h
  exact ⟨rfl,rfl,rfl,step_left e p a b,step_left e q b l,l⟩

#print axioms square_D
#print axioms zero_D
#print axioms lead_zero
#print axioms step_left
#print axioms square_step
end
end SigmaTwin
