import SigmaShiftInduct
import SigmaShiftExchange

/-! Choose normalized integral pivots on each subset. -/

namespace SigmaPad
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}
open SigmaPeak
variable {V : (I → ℚ) → Prop} {w : I → ℚ} {s : Finset I}


structure Space (V : (I → ℚ) → Prop) : Prop where
  zero : V 0
  sub : ∀ {e f},V e → V f → V (e-f)
  scale : ∀ (c : ℚ) {e},V e → V (c • e)

def Fits (p : ℕ) (V : (I → ℚ) → Prop) (s : Finset I) (j : I) (f : I → ℚ) :=
  V f ∧ Box p f 1 ∧ (∀ i,i∉s → f i=0) ∧ f j=1

def pick (p : ℕ) (V : (I → ℚ) → Prop) (s : Finset I) (j : I) :=
  if h : ∃ f,Fits p V s j f then h.choose else 0

omit [Fact p.Prime] [Fintype I] in
lemma chosen (h : Space V) (p : ℕ) (s : Finset I) (i : I) :
    V (pick p V s i) ∧ Box p (pick p V s i) 1 := by
  unfold pick
  split
  · rename_i a
    exact ⟨a.choose_spec.1,a.choose_spec.2.1⟩
  exact ⟨h.zero,by intro; simp⟩

omit [Fintype I] in
lemma scale {e : I → ℚ} (h : Box p e 1) (t : padicNorm p c≤1) : Box p (c • e) 1 := by
  intro i
  rw [Pi.smul_apply,smul_eq_mul,padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) t).trans (h i)

lemma smul (c : ℚ) (e w : I → ℚ) : form (c • e) w=c*form e w := by
  simp only [form,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

#print axioms chosen
#print axioms scale
#print axioms smul
end
end SigmaPad
