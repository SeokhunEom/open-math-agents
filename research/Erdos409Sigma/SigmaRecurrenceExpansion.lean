import SigmaRecurrenceBox

/-! At each residue class the matrix orbit has a Newton expansion, truncated by the operator relation after a bounded initial segment. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}

lemma expansion (T : Module.End ℚ (Space d)) (v : Space d) (n : ℕ) (j : Fin d) :
    ((T^n) v) j = ∑ i ∈ range (n+1),(((T-1)^i) v) j*n.choose i := by
  have p := (Commute.one_right (T-1)).add_pow n
  rw [sub_add_cancel] at p
  rw [p,LinearMap.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [one_pow,mul_one,Module.End.mul_apply,←nsmul_one,LinearMap.smul_apply,Module.End.one_apply,
    map_nsmul,Pi.smul_apply,nsmul_eq_mul,mul_comm]

lemma tail_zero (u : (M^d * (M^p-1)^d) x = 0) (h : d ≤ k) (w : d ≤ n) :
    ((M^p-1)^n) ((M^k) x) = 0 := by
  have c : Commute (M^p-1) M := ((Commute.refl M).pow_left p).sub_left (Commute.one_left M)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le w
  have t : ((M^p-1)^d) ((M^d) x)=0 := by
    rw [←Module.End.mul_apply,((c.pow_left d).pow_right d).eq,u]
  rw [add_comm d b,pow_add,Module.End.mul_apply,add_comm d l,pow_add,
    Module.End.mul_apply,←Module.End.mul_apply ((M^p-1)^d),((c.pow_left d).pow_right l).eq,
    Module.End.mul_apply,t,map_zero,map_zero]

#print axioms expansion
#print axioms tail_zero
end
end SigmaRecurrence
