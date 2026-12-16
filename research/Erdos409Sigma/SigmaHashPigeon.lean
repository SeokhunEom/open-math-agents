import SigmaHashPolynomial

/-! Pigeonhole integer coefficients to interpolate a finite sample with controlled height. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
open SigmaHash SigmaPaint MvPolynomial
variable {H : Type} [Fintype H] {P : Finset ℕ} {E : ℕ}

omit [Fintype I] in
lemma pigeon (x : I → H → ℕ) (u : ∀ i j,x i j ≤ B^E)
    (hb : 1 < B) (hd : 0 < D) (hc : (D+1)^Fintype.card H ≤ B)
    (A : Finset I) (v : scale H E*A.card < (D+1)^Fintype.card H) :
    ∃ f g : Cube H D → Fin (B^D), f ≠ g ∧ ∀ i ∈ A, score (x i) f = score (x i) g := by
  let F : (Cube H D → Fin (B^D)) → A → Fin (B^(scale H E*D)) :=
    fun f i => ⟨score (x i) f,score_lt _ _ hd hb hc (u i)⟩
  have z : ¬Function.Injective F := by
    intro hi
    have a := Fintype.card_le_of_injective F hi
    simp only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at a
    rw [←pow_mul,←pow_mul,mul_comm (scale H E) D,mul_assoc] at a
    exact (Nat.pow_lt_pow_right hb (Nat.mul_lt_mul_of_pos_left v hd)).not_ge a
  unfold Function.Injective at z
  push Not at z
  obtain ⟨f,g,e,t⟩ := z
  exact ⟨f,g,t,fun i h => congrArg Fin.val (congrFun e ⟨i,h⟩)⟩

#print axioms pigeon
end
end SigmaSieveHash
