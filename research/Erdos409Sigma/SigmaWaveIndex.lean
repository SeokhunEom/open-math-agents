import SigmaPinRank

/-! A label from a list of size at most the original level can be folded into a new polynomially comparable level. -/

namespace SigmaWave
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain constants)
open SigmaLookup (lookup Short Small mem_lookup)
open SigmaGenericPair (variableAt)
open SigmaWidePath (Tables)
variable {u : Ultrafilter ℕ} {M L R : ℕ → ℕ} {l : Tendsto M u atTop}
variable {X : Type} {f : ℕ → X} {k : ℕ} {C : ℕ → Finset ℕ} {j n : ℕ}

def slot (s : Finset ℕ) (j : ℕ) :=
  if g : j∈s then (s.equivFin ⟨j,g⟩).val else 0

def readSlot (s : Finset ℕ) (n : ℕ) :=
  if g : n< s.card then (s.equivFin.symm ⟨n,g⟩).val else 0

lemma read_slot {s : Finset ℕ} (h : j∈s) : readSlot s (slot s j)=j := by
  simp [readSlot,slot,h]

lemma slot_small (s : Finset ℕ) (j : ℕ) : slot s j≤ s.card := by
  unfold slot
  split
  · exact (Fin.isLt _).le
  exact Nat.zero_le _

def encode (C : ℕ → Finset ℕ) (n j : ℕ) := Nat.pair (n^2) (slot (C n) j)

def decode (C : ℕ → Finset ℕ) (r : ℕ) : ℕ × ℕ :=
  let m := (Nat.unpair r).1.sqrt
  (m,readSlot (C m) (Nat.unpair r).2)

lemma decode_encode (h : j∈C n) : decode C (encode C n j)=(n,j) := by
  simp [decode,encode,read_slot h]

lemma upper (a : 2≤ n) (b : (C n).card≤ n) (j : ℕ) : encode C n j≤ n^6 := by
  have h : slot (C n) j≤ n^2 :=
    (slot_small _ _).trans (b.trans (Nat.le_self_pow (by decide) _))
  have t := Nat.pair_lt_max_add_one_sq (n^2) (slot (C n) j)
  rw [max_eq_left h] at t
  have w : n^2+1≤ n^3 := by
    nlinarith [Nat.pow_le_pow_left a 2,Nat.mul_le_mul_right (n^2) a]
  exact t.le.trans ((Nat.pow_le_pow_left w 2).trans (by rw [←pow_mul]))

#print axioms read_slot
#print axioms slot_small
#print axioms decode_encode
#print axioms upper
end
end SigmaWave
