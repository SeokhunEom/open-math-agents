import SigmaControlledRoute

/-! Pull positions back along an integral shift to the first buffered block. -/

namespace SigmaControlled
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : SigmaCorrespondence.Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {a q r b c t w u v a' q' r' b' c' t' w' : L}
open SigmaCorrespondence (Axes phi flow compare_flow Separates Step generated Compatible implicit_value)
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {s s' : L}
variable {P : Route F} {u v p h : ℤ} {W : Submodule F L}

lemma earlier (m : ℕ) (a : 2 ≤ p) (j : ℤ) (b : m+1 ≤ j) :
    ∃ q : ℕ,∃ z : ℤ,m+1 ≤ z ∧ z ≤ m+p ∧ j=z+q*p := by
  suffices f : ∀ t : ℕ,∀ j : ℤ, j ≤ t → m+1 ≤ j →
      ∃ q : ℕ,∃ z : ℤ,m+1 ≤ z ∧ z ≤ m+p ∧ j=z+q*p from f j.toNat j (by omega) b
  intro t
  induction t with
  | zero => intro j e h; omega
  | succ t ih =>
    intro j e h
    by_cases w : j ≤ m+p
    · exact ⟨0,j,h,w,by simp⟩
    obtain ⟨q,z,l,r,k⟩ := ih (j-p) (by omega) (by omega)
    refine ⟨q+1,z,l,r,?_⟩
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    omega

#print axioms earlier
end
end SigmaControlled
