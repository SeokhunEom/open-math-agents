import SigmaHashGreedy

/-! Enough distinct prime congruences force equality. Apply this to bound collisions of two distinct points. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
open SigmaHash SigmaPaint MvPolynomial
variable {H : Type} [Fintype H] {P : Finset ℕ} {E : ℕ}

def Large (P : Finset ℕ) (B : ℕ) : Prop := ∀ p ∈ P,p.Prime ∧ B < p

lemma certify {a b : ℕ} (hb : 1 < B) (h : Large P B)
    (w : E ≤ P.card) (x : a < B^E) (y : b < B^E) (t : ∀ p ∈ P,(a:ZMod p) = b) :
    a = b := by
  have u : B^E ≤ ∏ p ∈ P,p := by
    refine (Nat.pow_le_pow_right hb.le w).trans ?_
    rw [←prod_const]
    exact prod_le_prod (fun p hp => (h p hp).2.le)
  wlog e : a ≤ b
  · exact (this hb h w y x (fun p hp => (t p hp).symm) u (by omega)).symm
  have m : ∏ p ∈ P,p ∣ b-a := by
    refine prod_primes_dvd _ (fun p hp => (h p hp).1.prime) ?_
    intro p hp
    exact (Nat.modEq_iff_dvd' e).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp (t p hp))
  by_contra z
  have g := Nat.le_of_dvd (show 0 < b-a by omega) m
  omega

omit [Fintype I] [Fintype H] in
lemma few (hb : 1 < B) (h : Large P B)
    (x : I → H → ℕ) (xi : Function.Injective x) (u : ∀ i j,x i j ≤ B^E) :
    Few (fun p => residue p x) P E := by
  intro i j e
  by_contra! l
  apply e
  apply xi
  funext z
  let S := P.filter fun p => residue p x i = residue p x j
  have a (t) : x t z < B^(E+1) :=
    (u t z).trans_lt (Nat.pow_lt_pow_right hb (by omega))
  exact certify (P := S) hb (fun p hp => h p (mem_filter.mp hp).1) l
    (a i) (a j) (fun p hp => congrFun (mem_filter.mp hp).2 z)

#print axioms certify
#print axioms few
end
end SigmaSieveHash
