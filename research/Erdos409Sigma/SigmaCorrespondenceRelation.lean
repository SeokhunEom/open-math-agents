import SigmaCorrespondenceShift

/-! A shift transports any prescribed linear recurrence over the constant field. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {P : Path F} {u v p h : ℤ} {W : Submodule F L}

def Linear (c : Fin (d+1) → F) (A : ℤ → L) (i : ℤ) :=
  A (i+((d+1 : ℕ) : ℤ))=∑ j,(c j:L)*A (i+(j.val : ℤ))

def Both (c : Fin (d+1) → F) (P : Path F) (i : ℤ) :=
  Linear c P.A i ∧ Linear c P.Q i

variable {c : Fin (d+1) → F}

lemma Graph.sum (G : Graph L) {I : Type} (s : Finset I) (x y : I → L)
    (a : ∀ i,G (x i) (y i)) : G (∑ i ∈ s,x i) (∑ i ∈ s,y i) := by
  induction s using Finset.induction_on with
  | empty => simpa using G.zero
  | @insert i s h t =>
    rw [sum_insert h,sum_insert h]
    exact G.add (a i) t

lemma Linear.transfer {A : ℤ → L} (e : Linear c A u) (f : G.Fixes F)
    (k : ∀ i : ℕ,G (A (u+i)) (A (v+i))) : Linear c A v :=
  (G.eq (k (d+1)) (G.sum univ (fun j => (c j:L)*A (u+j.val))
    (fun j => (c j:L)*A (v+j.val)) (fun j => G.mul (f _ (c j).property) (k j.val)))).mp e

lemma Shift.advance (s : Shift G P n) (a : -(n:ℤ) ≤ u) (b : Both c P u) :
    Both c P (u+n) := by
  have k (i : ℕ) : Match G P (u+i) (u+n+i) := by
    rw [add_right_comm]
    exact s.2.2 _ (by omega)
  exact ⟨b.1.transfer s.2.1 (fun i => (k i).1),b.2.transfer s.2.1 (fun i => (k i).2)⟩

#print axioms Graph.sum
#print axioms Linear.transfer
#print axioms Shift.advance
end
end SigmaCorrespondence
