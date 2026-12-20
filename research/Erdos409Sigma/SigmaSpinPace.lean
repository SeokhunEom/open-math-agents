import SigmaSpinSpecialize

/-! Clear the denominators of two nonzero logarithmic rates before fixing the band. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {F K R C : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Field C]
variable {S : Subalgebra F K} {D : K →+ K} {φ : K →+* R} {ι : K →+* C}
variable {a q r t x y : K} {s : ℚ} {n i j L : ℕ}
variable {α β : ℚ} {ψ : K →+* C}

def pace (L : ℕ) (α β : ℚ) :=
  ∃ i j : ℕ, 0< i ∧ 0< j ∧ 3*i≤ L ∧ 3*j≤ L ∧
    ((i:ℚ)*α=(j:ℚ)*β ∨ (i:ℚ)*α+(j:ℚ)*β=0)

def width (α β : ℚ) := 3*((β/α).num.natAbs+(β/α).den)

lemma runs (u : α≠0) (v : β≠0) (h : width α β≤ L) : pace L α β := by
  let z := β/α
  change 3*(z.num.natAbs+z.den)≤ L at h
  refine ⟨z.num.natAbs,z.den,Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (div_ne_zero v u)),
    z.den_pos,by omega,by omega,?_⟩
  have e : (z.num:ℚ)*α=z.den*β := by
    have d : (z.den:ℚ)≠0 := Nat.cast_ne_zero.mpr z.den_ne_zero
    have k : (z.num:ℚ)/z.den=β/α := z.num_div_den
    rw [div_eq_div_iff d u,mul_comm β] at k
    exact k
  rcases Int.natAbs_eq z.num with r|r
  · left
    rw [r,Int.cast_natCast] at e
    exact e
  right
  rw [r,Int.cast_neg,Int.cast_natCast] at e
  linear_combination -e

def level (s : ℚ) := 4+width (-2*(1+s)) 1+width (-2*(1+s)) s+width 1 s

lemma paces (m : s≠0) (n : 1+s≠0) :
    4≤ level s ∧ pace (level s) (-2*(1+s)) 1 ∧
      pace (level s) (-2*(1+s)) s ∧ pace (level s) 1 s := by
  have k : -2*(1+s)≠0 := mul_ne_zero (by norm_num) n
  unfold level
  exact ⟨by omega,runs k one_ne_zero (by omega),runs k m (by omega),runs one_ne_zero m (by omega)⟩

#print axioms runs
#print axioms paces
end
end SigmaSpin
