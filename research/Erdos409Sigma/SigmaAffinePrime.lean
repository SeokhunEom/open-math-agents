import SigmaAffineLength

/-! The input here has the same prime and transition conditions as the quintic prime-chain problem. -/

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

def Quintic (N K : ℕ) (a q : ℕ → ℕ) :=
  (∀ i ≤ K, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
    a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) ∧
  (∀ i < K, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1))

lemma Quintic.toPath (h : Quintic N K A₀ Q₀) (p : 8 ≤ R) (z : R^2048 ≤ (N:ℤ))
    (l : ∀ i < K,Link (L i) R (Q₀ i) (Q₀ (i+1))) :
    Path K R (fun i => Q₀ i) (fun i => A₀ i) L := by
  refine ⟨?_,l,?_⟩
  · intro i t
    obtain ⟨_,pr,_,a,q,ha,hq,b⟩ := h.1 i t
    have w : A₀ i ≤ Q₀ i^3 := by
      apply le_of_mul_le_mul_right _ (pow_pos pr.pos 2)
      rw [←pow_add]
      exact b.trans (Nat.pow_le_pow_left hq.le 5)
    exact prime_sample p (z.trans (by omega)) (z.trans (by omega))
      (by exact_mod_cast w) pr q a
  intro i hi
  unfold Row tri
  exact_mod_cast h.2 i hi

theorem Quintic.length (h : Quintic N K A₀ Q₀) (p : 8 ≤ R) (z : R^2048 ≤ (N:ℤ))
    (l : ∀ i < K,Link (L i) R (Q₀ i) (Q₀ (i+1)))
    (a : i+2 ≤ K) (t : R^600*A₀ i ≤ (Q₀ i:ℤ)^3) (S : Finset ℚ)
    (c : ∀ j,0 < j → j+4 < K → (L j).slope ∈ S) :
    K ≤ 2*S.card^2+6 :=
  (h.toPath p z l).length a t S c

#print axioms Quintic.toPath
#print axioms Quintic.length
end
end SigmaAffineLift
