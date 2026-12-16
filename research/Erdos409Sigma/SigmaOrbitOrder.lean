import SigmaOrbitFirst
import SigmaOrbitLeibniz

/-! The first nonvanishing order of a product is the sum of the orders of its factors. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable {P : K → Prop}

lemma Place.sum {ι : Type} (t : Place D P) {s : Finset ι} {f : ι → K}
    (h : ∀ i∈s,P (f i)) : P (∑ i∈s,f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using t.zero
  | @insert i s h₁ ih =>
    rw [sum_insert h₁]
    exact t.add (h _ (mem_insert_self _ _)) (ih fun j k => h _ (mem_insert_of_mem k))

lemma iterate_mem (hx : x∈pool D) (n : ℕ) : D^[n] x∈pool D := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact closed ih

lemma Place.right (t : Place D P) (v : y∈pool D) (a : P x) : P (x*y) :=
  mul_comm y x ▸ t.mul v a

lemma Vanishes.unique (a : Vanishes D P x n) (b : Vanishes D P x m) : n=m := by
  rcases lt_trichotomy n m with h|h|h
  · exact (a.2 (b.1 n h)).elim
  · exact h
  · exact (b.2 (a.1 m h)).elim

variable [CharZero F]

lemma Vanishes.mul (t : Place D P) (hx : x∈pool D) (hy : y∈pool D)
    (a : Vanishes D P x n) (b : Vanishes D P y m) : Vanishes D P (x*y) (n+m) := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have nat (i : ℕ) : (i:K) ∈ pool D := fixed (D.map_natCast _)
  let f (k i : ℕ) := (k.choose i:K)*D^[i] x*D^[k-i] y
  have kill (k i : ℕ) (h : i < n ∨ k-i < m) : P (f k i) := by
    rcases h with h|h
    · exact t.right (iterate_mem hy _) (t.mul (nat _) (a.1 _ h))
    · exact t.mul (product_mem (nat _) (iterate_mem hx _)) (b.1 _ h)
  constructor
  · intro k h
    rw [leibniz]
    exact t.sum fun i hi => kill k i (by have := mem_range.mp hi; omega)
  rw [leibniz]
  intro z
  have v : P (∑ i∈(range (n+m+1)).erase n,f (n+m) i) := by
    apply t.sum
    intro i hi
    have e := (mem_erase.mp hi).1
    have l := mem_range.mp (mem_erase.mp hi).2
    exact kill (n+m) i (by omega)
  have r : n ∈ range (n+m+1) := mem_range.mpr (by omega)
  rw [sum_erase_eq_sub r] at v
  have y' := t.sub z v
  change P ((∑ i∈range (n+m+1), f (n+m) i)-((∑ i∈range (n+m+1), f (n+m) i)-f (n+m) n)) at y'
  rw [sub_sub_cancel] at y'
  dsimp only [f] at y'
  rw [Nat.add_sub_cancel_left] at y'
  rcases t.prime (product_mem (nat _) (iterate_mem hx n)) (iterate_mem hy m) y' with g|g
  · rcases t.prime (nat _) (iterate_mem hx n) g with u|u
    · exact t.scalar (D.map_natCast _) (by exact_mod_cast
        (Nat.choose_pos (show n ≤ n+m by omega)).ne') u
    · exact a.2 u
  exact b.2 g

#print axioms Place.sum
#print axioms iterate_mem
#print axioms Place.right
#print axioms Vanishes.unique
#print axioms Vanishes.mul
end
end SigmaOrbit
