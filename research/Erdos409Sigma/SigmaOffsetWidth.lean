import SigmaOffsetRigidity

/-! A six-step consequence of the general lifting lemma, valid up to the quintic cap. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
open SigmaAffineLift.Change
variable {R a b : ℤ} {K i N : ℕ} {U V : ℕ → ℤ} {L : ℕ → Change} {A₀ Q₀ : ℕ → ℕ}
set_option exponentiation.threshold 5000

lemma negative {F : ℕ → ℚ[X]} {G : ℕ → ℚ} (d : 4 ≤ K)
    (p : Track K R U V F G) (c : ∀ i < 4,G i=1) : False := by
  have g := rigid F U (fun _ v => p.upper (v.trans d))
    (fun _ v => (p.sample _ (v.trans d)).odd)
    (fun i t => by rw [←c i t];exact p.fits i (t.trans_le d))
  have h := p.point (Nat.zero_le _)
  rw [g,eval_neg,eval_X] at h
  have w := p.sample 0 (Nat.zero_le _)
  have a := w.base3
  have b := w.coef3
  have : -U 0=V 0 := by exact_mod_cast h
  omega

def shift (q r : ℤ) : Change := ⟨1,r-q,1⟩

lemma shift_link (p : 8 ≤ R) (l : |r-q| ≤ R) : Link (shift q r) R q r := by
  have v : Size R 1 1 := (.raise (.one p) (by decide))
  exact ⟨v,⟨p,by rw [pow_one];exact l⟩,v,one_ne_zero,one_ne_zero,by simp [shift]⟩

theorem six_steps (h : Quintic N 6 A₀ Q₀) (p : 8 ≤ R) (z : R^2048 ≤ (N:ℤ)) :
    ∃ i < 6,R < |(Q₀ (i+1):ℤ)-Q₀ i| := by
  by_contra! v
  have l := h.toPath (L:=fun j => shift (Q₀ j) (Q₀ (j+1))) p z
    (fun j b => shift_link p (v j b))
  obtain ⟨F,f⟩ := Path.lift (K:=4) l
  exact negative le_rfl f (fun j _ => by simp [shift,Change.slope])

#print axioms negative
#print axioms shift_link
#print axioms six_steps
end
end SigmaOffset
