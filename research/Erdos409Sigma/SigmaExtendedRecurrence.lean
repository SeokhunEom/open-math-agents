import SigmaExtendedShift

/-! A simultaneous linear recurrence and continuation through the next position for variable scales. -/

namespace SigmaExtended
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

open SigmaCorrespondence (Linear dependence)

def Both (c : Fin (d+1) → F) (P : Route F) (i : ℤ) :=
  Linear c P.A i ∧ Linear c P.Q i

variable {c : Fin (d+1) → F}

lemma Shift.advance (s : Shift G P n) (a : -(n:ℤ) ≤ u) (b : Both c P u) :
    Both c P (u+n) := by
  have k (i : ℕ) : Match G P (u+i) (u+n+i) := by
    rw [add_right_comm]
    exact s.2.2 _ (by omega)
  exact ⟨b.1.transfer s.2.1 (fun i => (k i).1),b.2.transfer s.2.1 (fun i => (k i).2)⟩

lemma first (P : Route F) (n : ℕ) [FiniteDimensional F W]
    (a : ∀ i : ℤ,0 ≤ i → Inside P W i) :
    ∃ d : ℕ,∃ c : Fin (d+1) → F,∀ i : ℕ,i < n → Both c P i := by
  let V := Fin n → Bool → W
  let v (j : ℕ) (i : Fin n) (b : Bool) : W :=
    if b then ⟨P.A (i.val+(j:ℤ)),(a _ (by omega)).1⟩
    else ⟨P.Q (i.val+(j:ℤ)),(a _ (by omega)).2⟩
  obtain ⟨d,c,k⟩ := dependence F V v
  refine ⟨d,c,?_⟩
  intro i h
  have e (b : Bool) := congrArg (fun w : V => ((w ⟨i,h⟩ b : W):L)) k
  simp only [V,Finset.sum_apply,Pi.smul_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower] at e
  constructor
  · exact e true
  exact e false

def Structured (P : Route F) := (∃ d,Frequent P d) ∧ Types P

theorem Structured.forward [CharZero L] (h : Structured P) :
    ∃ d : ℕ,∃ c : Fin (d+1) → F,∀ i : ℕ,Both c P i := by
  obtain ⟨_,n,s,W,inst,a⟩ := shift h.1 h.2
  obtain ⟨d,c,g⟩ := first P n a
  refine ⟨d,c,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases b : i < n
    · exact g i b
    have t := s.1
    have k := s.advance (by omega) (ih (i-n) (by omega))
    rwa [show ((i-n : ℕ) : ℤ)+n=i by omega] at k

theorem Structured.extend [CharZero L] (h : Structured P) {c : Fin (d+1) → F}
    (a : ∀ i : ℤ,i < 0 → Both c P i) : Both c P 0 := by
  obtain ⟨_,n,s,_⟩ := shift h.1 h.2
  have b := s.1
  simpa using s.advance le_rfl (a (-(n:ℤ)) (by omega))

#print axioms Shift.advance
#print axioms first
#print axioms Structured.forward
#print axioms Structured.extend
end
end SigmaExtended
