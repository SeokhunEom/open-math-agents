import SigmaPadCertificate
import SigmaPadRound

/-! A rounded point reads every tested coefficient row modulo the prime. -/

namespace SigmaPad
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}
open SigmaPeak
variable {V : (I → ℚ) → Prop} {w : I → ℚ} {s : Finset I}

variable {W : (Cube I → ℚ) → Prop} {X Y : I → ℚ} {t : ℕ}

def Guard (p : ℕ) (W : (Cube I → ℚ) → Prop) (X o a q Y : I → ℚ) :=
  ∃ T : (I → ℚ) → Prop,T o ∧ T a ∧ T q ∧
    (∀ e,T e → padicNorm p (form e X-form e Y)<1) ∧
    ∀ x y b r,T x → T y → padicNorm p (form b X)=1 → padicNorm p (form r X)=1 →
      W (equation o x y b r) → T b ∧ T r

lemma compare (b : Box p e ((p:ℚ)^t)) (h : Box p (X-Y) (((p:ℚ)^(t+1))⁻¹)) :
    padicNorm p (form e X-form e Y)<1 := by
  have g : form e X-form e Y=form e (X-Y) := by
    simp only [form,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [g]
  apply (box_form b h (SigmaCoarse.positive _ _).le (inv_pos.mpr (SigmaCoarse.positive _ _)).le).trans_lt
  rw [←div_eq_mul_inv,div_lt_one (SigmaCoarse.positive _ _)]
  apply pow_lt_pow_right₀ _ (Nat.lt_succ_self _)
  exact_mod_cast (Fact.out : p.Prime).one_lt

theorem certify (h : Certificate p W X k ((p:ℚ)^t))
    (v : Box p (X-Y) (((p:ℚ)^(t+1))⁻¹))
    (c : Box p o ((p:ℚ)^k)) (d : Box p a ((p:ℚ)^k)) (f : Box p q ((p:ℚ)^k))
    (c₁ : padicNorm p (form o X)≤1) (d₁ : padicNorm p (form a X)≤1)
    (f₁ : padicNorm p (form q X)≤1) : Guard p W X o a q Y := by
  obtain ⟨m,J,s,g,start,acc⟩ := h.proof
  refine ⟨Test p m J,start o c c₁,start a d d₁,start q f f₁,?_,?_⟩
  · exact fun _ e => compare (g.test e).1 v
  intro x y b r u w e t₀ z
  exact g.advance (start o c c₁) u w (by rwa [s]) (by rwa [s]) (acc _ z)

#print axioms compare
#print axioms certify
end
end SigmaPad
