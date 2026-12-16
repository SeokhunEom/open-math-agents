import SigmaAffineCeiling

/-! Uniform length estimates with no separately supplied list and in the special case of small additive changes. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}
variable {e h : Change}
open Change
set_option exponentiation.threshold 5000
variable {t w : ℚ}
variable {A B : ℚ[X]} {l' : ℚ}
variable {D : ℚ[X]} {m n : ℚ}
variable {K i j : ℕ} {U V' : ℕ → ℤ} {L : ℕ → Change} {F : ℕ → ℚ[X]} {G : ℕ → ℚ}
variable {N : ℕ} {A₀ Q₀ : ℕ → ℕ}

def slopes (R : ℤ) : Finset ℚ :=
  ((Icc (-R) R) ×ˢ (Icc (-R) R)).image fun t => (t.1:ℚ)/t.2

lemma Change.Link.mem (p : Link e R q r) : e.slope ∈ slopes R := by
  refine mem_image.mpr ⟨(e.u,e.d),mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_⟩,rfl⟩
  · simpa using (abs_le.mp p.mul.bound)
  simpa using (abs_le.mp p.den.bound)

lemma slopes_count (p : 8 ≤ R) : (slopes R).card ≤ (2*R.toNat+1)^2 := by
  apply card_image_le.trans
  rw [card_product,Int.card_Icc,←sq,show (R+1- -R).toNat=2*R.toNat+1 by omega]

theorem Quintic.uniform (h : Quintic N K A₀ Q₀) (p : 8 ≤ R) (z : R^2048 ≤ (N:ℤ))
    (l : ∀ j < K,Link (L j) R (Q₀ j) (Q₀ (j+1)))
    (a : i+2 ≤ K) (t : R^600*A₀ i ≤ (Q₀ i:ℤ)^3) :
    K ≤ 2*(2*R.toNat+1)^4+6 := by
  apply (h.length p z l a t (slopes R) (fun j _ e => (l j (by omega)).mem)).trans
  have k := Nat.pow_le_pow_left (slopes_count p) 2
  rw [←pow_mul] at k
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 k) _

theorem Quintic.shifts (h : Quintic N K A₀ Q₀) (p : 8 ≤ R) (z : R^2048 ≤ (N:ℤ))
    (l : ∀ j < K,|(Q₀ (j+1):ℤ)-Q₀ j| ≤ R)
    (a : i+2 ≤ K) (t : R^600*A₀ i ≤ (Q₀ i:ℤ)^3) : K ≤ 8 := by
  let L : ℕ → Change := fun j => ⟨1,(Q₀ (j+1):ℤ)-Q₀ j,1⟩
  have v : Size R 1 1 := (.raise (.one p) (by decide))
  have w (j : ℕ) (e : j < K) : Link (L j) R (Q₀ j) (Q₀ (j+1)) :=
    ⟨v,⟨p,by rw [pow_one];exact l j e⟩,v,one_ne_zero,one_ne_zero,by simp [L]⟩
  simpa using h.length p z w a t {1} (fun j _ _ => by simp [L,Change.slope])

#print axioms Change.Link.mem
#print axioms slopes_count
#print axioms Quintic.uniform
#print axioms Quintic.shifts
end
end SigmaAffineLift
