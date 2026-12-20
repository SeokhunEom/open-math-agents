import Mathlib

/-! A logarithmic flow may differentiate its coefficient field as well as its coordinates. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {ρ : K → R} {n : ℕ} {x y : K}

structure Test (W : Submodule F K) (U : Submodule F R) (D : K →+ K) (ρ : K → R) : Prop where
  stable : ∀ ⦃x⦄, x∈W → D x∈W
  scalar : ∀ c : F, ∃ d : F, ∀ x : K, D (c • x) = c • D x + d • x
  into : ∀ ⦃x⦄, x∈W → ρ x∈U
  add : ∀ ⦃x y⦄, x∈W → y∈W → ρ (x+y)=ρ x+ρ y
  mul : ∀ (c : F) ⦃x⦄, x∈W → ρ (c • x)=c • ρ x

def van (D : K →+ K) (ρ : K → R) (n : ℕ) (x : K) : Prop := ∀ j < n, ρ (D^[j] x) = 0

lemma van_succ : van D ρ (n+1) x ↔ van D ρ n x ∧ ρ (D^[n] x)=0 := by
  constructor
  · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi),h n (Nat.lt_succ_self n)⟩
  rintro ⟨h,e⟩ i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|w
  · exact e
  exact h i w

lemma shift (h : van D ρ (n+1) x) : van D ρ n (D x) :=
  fun i hi => by rw [←iterate_succ_apply]; exact h _ (Nat.succ_lt_succ hi)

variable (h : Test W U D ρ)
include h
lemma Test.iter (xw : x∈W) (n : ℕ) : D^[n] x∈W := by
  induction n with
  | zero => exact xw
  | succ n ih => rw [iterate_succ_apply']; exact h.stable ih

lemma Test.sum (a : x∈W) (b : y∈W) (n : ℕ) :
    ρ (D^[n] (x+y)) = ρ (D^[n] x)+ρ (D^[n] y) := by
  have e : D^[n] (x+y) = D^[n] x + D^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [iterate_succ_apply',ih,map_add]
  rw [e]
  exact h.add (h.iter a _) (h.iter b _)

#print axioms van_succ
#print axioms shift
#print axioms Test.iter
#print axioms Test.sum
end
end SigmaContact
