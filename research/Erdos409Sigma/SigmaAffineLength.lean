import SigmaAffineDouble

/-! A quadratic bound for prime paths with a single low cofactor and a prescribed supply of slopes. -/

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

theorem Path.length (h : Path K R U V' L) (a : i+2 ≤ K) (t : R^600*V' i ≤ U i^3)
    (S : Finset ℚ) (c : ∀ j,0 < j → j+4 < K → (L j).slope ∈ S) :
    K ≤ 2*S.card^2+6 := by
  by_cases v : K ≤ 4
  · omega
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ K)
  obtain ⟨F,g⟩ := h.lift
  have d := g.double (by omega) (by omega : i ≤ l) t
  have w := SigmaTwin.length d (fun j hj => (g.sample j hj.le).coef3)
    S (fun j u z => c _ u (by omega))
  omega

theorem Path.long (h : Path K R U V' L) (S : Finset ℚ)
    (c : ∀ j,0 < j → j+4 < K → (L j).slope ∈ S) (l : 2*S.card^2+6 < K) :
    ∃ F,Track (K-2) R U V' F (fun j => (L j).slope) ∧
      ∀ i ≤ K-2,(F i).natDegree=3 ∧ U i^3 < R^600*V' i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ K)
  rw [Nat.add_sub_cancel]
  obtain ⟨F,g⟩ := h.lift
  refine ⟨F,g,(g.either (by omega)).resolve_left ?_⟩
  intro b
  have w := SigmaTwin.length b (fun j hj => (g.sample j hj.le).coef3)
    S (fun j u z => c _ u (by omega))
  omega

#print axioms Path.length
#print axioms Path.long
end
end SigmaAffineLift
