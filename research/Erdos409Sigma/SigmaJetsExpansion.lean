import SigmaFreshSubsequence

/-! Divided derivatives give multiplicative Taylor coefficients. -/

namespace SigmaJets
noncomputable section
open Filter Finset Module OAI.NumberTheory.Transcendence.Fields
open scoped Classical
variable {L : Type} [Field L] [CharZero L] {K : Subfield L} {I : Type} [Fintype I]
variable {z : I → L} {x y : L} {n m : ℕ}

open Nat

omit [CharZero L] in
lemma general (D : Derivation K L L) (n : ℕ) (x y : L) :
    D^[n] (x*y)=∑ ij∈antidiagonal n,choose n ij.1 • (D^[ij.1] x * D^[ij.2] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M:=L) (fun i j => D^[i] x * D^[j] y) n]
    simp only [Function.iterate_succ_apply',ih,map_sum,map_nsmul,Derivation.leibniz,
      smul_eq_mul,smul_add,sum_add_distrib]
    simp_rw [mul_comm (D^[_] y)]
    apply congrArg (_+·)
    apply sum_congr rfl
    intro ij hi
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.mp hi).symm]

def part (D : Derivation K L L) (n : ℕ) (x : L) := D^[n] x / n.factorial

lemma product (D : Derivation K L L) (n : ℕ) (x y : L) :
    part D n (x*y)=∑ ij∈antidiagonal n,part D ij.1 x * part D ij.2 y := by
  unfold part
  rw [general,sum_div]
  apply sum_congr rfl
  rintro ⟨i,j⟩ h
  have h : i+j=n := mem_antidiagonal.mp h
  subst n
  simp only [nsmul_eq_mul]
  have e : ((i+j).choose i : L)*i.factorial*j.factorial=(↑(i+j).factorial:L) := by
    rw [Nat.choose_symm_of_eq_add (show i+j=i+j from rfl)]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have t (n : ℕ) : (n.factorial:L)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [div_eq_mul_inv]
  have h₁ := mul_inv_cancel₀ (t (i+j))
  have h₂ := mul_inv_cancel₀ (t i)
  have h₃ := mul_inv_cancel₀ (t j)
  linear_combination
    (D^[i] x * D^[j] y * (↑(i+j).factorial : L)⁻¹ * (↑i.factorial:L)⁻¹ * (↑j.factorial:L)⁻¹) * e
    + (D^[i] x * D^[j] y * (↑i.factorial : L)⁻¹ * (↑j.factorial:L)⁻¹) * h₁
    - ((↑((i+j).choose i):L) * D^[i] x * D^[j] y * (↑(i+j).factorial : L)⁻¹ * (↑j.factorial:L)⁻¹ * (↑j.factorial:L)) * h₂
    - ((↑((i+j).choose i):L) * D^[i] x * D^[j] y * (↑(i+j).factorial : L)⁻¹) * h₃

#print axioms general
#print axioms product
end
end SigmaJets
