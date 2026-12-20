import SigmaIndexUnit

/-! Compose, reverse and evaluate rational rescalings. -/

namespace SigmaIndex
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaMinor
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}
variable {S T : (I → ℚ) → Prop} {u v : I → ℤ} {d g : ℕ} {r t : ℚ}

open SigmaForecast (Duo)
variable {e f b c : Duo I} {L A Q : ℕ}


structure Ratio (L : ℕ) (e f : Duo I) (r : ℚ) : Prop where
  ne : r≠0
  good : Safe L r
  root : e.2 = r • f.2
  lin : f.1 = r^2 • e.1

omit [Fintype I] [DecidableEq I] in
lemma Ratio.refl (e : Duo I) (L : ℕ) : Ratio L e e 1 :=
  ⟨one_ne_zero,fun _ _ _ => padicNorm.one,by simp,by simp⟩

omit [Fintype I] [DecidableEq I] in
lemma Ratio.inv (h : Ratio L e f r) : Ratio L f e r⁻¹ := by
  refine ⟨inv_ne_zero h.ne,?_,?_,?_⟩
  · intro p a w
    have : Fact p.Prime := ⟨a⟩
    rw [SigmaCoarse.norm_inv,h.good p a w,inv_one]
  · rw [h.root,smul_smul,inv_mul_cancel₀ h.ne,one_smul]
  rw [h.lin,smul_smul,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ h.ne),one_smul]

omit [Fintype I] [DecidableEq I] in
lemma Ratio.trans (h : Ratio L e f r) (w : Ratio L f b t) : Ratio L e b (r*t) := by
  refine ⟨mul_ne_zero h.ne w.ne,?_,?_,?_⟩
  · intro p a y
    have : Fact p.Prime := ⟨a⟩
    rw [padicNorm.mul,h.good p a y,w.good p a y,one_mul]
  · rw [h.root,w.root,smul_smul]
  rw [w.lin,h.lin,smul_smul,mul_pow,mul_comm]

omit [DecidableEq I] in
lemma Ratio.eval (h : Ratio L e f r) (x : I → ℚ) :
    form e.2 x=r*form f.2 x ∧ form f.1 x=r^2*form e.1 x := by
  rw [h.root,h.lin,SigmaPad.smul,SigmaPad.smul]
  exact ⟨rfl,rfl⟩

#print axioms Ratio.refl
#print axioms Ratio.inv
#print axioms Ratio.trans
#print axioms Ratio.eval
end
end SigmaIndex
