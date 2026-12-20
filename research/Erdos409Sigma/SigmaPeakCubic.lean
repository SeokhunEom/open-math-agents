import SigmaJetsInverse

/-! Cubic testing on a row of formal power series coefficients. -/

namespace SigmaPeak
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}

open Nat
variable {L : Type} [CommRing L]

def conv (x y : ℕ → L) (n : ℕ) := ∑ i ∈ antidiagonal n,x i.1*y i.2

def coeff (J : ℕ → I → L) (e : I → L) (n : ℕ) := form e (J n)

def cube (J : ℕ → I → L) (n : ℕ) : Cube I → L :=
  fun i => conv (conv (fun t => J t i.1) (fun t => J t i.2.1)) (fun t => J t i.2.2) n

lemma trilinear (e f g a b c : I → L) :
    form (tensor e f g) (tensor a b c)=form e a*form f b*form g c := by
  simp only [form,tensor,Fintype.sum_prod_type]
  rw [sum_mul,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc (e i*a i),sum_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem eval (J : ℕ → I → L) (e f g : I → L) (n : ℕ) :
    form (tensor e f g) (cube J n)=conv (conv (coeff J e) (coeff J f)) (coeff J g) n := by
  have a (i j k) : form e (J i) * form f (J j) * form g (J k) =
      ∑ s,tensor e f g s*tensor (J i) (J j) (J k) s := (trilinear _ _ _ _ _ _).symm
  change (∑ s,tensor e f g s*cube J n s)=_
  simp only [coeff,conv,cube,sum_mul,mul_sum,a]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  rfl

#print axioms trilinear
#print axioms eval
end
end SigmaPeak
