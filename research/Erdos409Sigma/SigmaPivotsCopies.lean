import SigmaPivotsAvoid

/-! Obtain any prescribed number of independent rows without a cardinality or proportion hypothesis. -/

namespace SigmaWide
noncomputable section
open Finset Filter MvPolynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {T : ℕ → Type} {H A : Type}
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog SigmaVojta
open SigmaPaint (point)
open SigmaPick (specialize specialize_eval specialize_box survives diagonal lift_eval split split_injective)

variable [Finite H] [Finite A] [∀ n,Nonempty (T n)]

theorem copies (l : Tendsto (fun n : ℕ => n) u atTop)
    (x : ℕ → A → ℕ) (y : ∀ n,T n → H → ℕ)
    (v : AlgebraicIndependent ℚ (Z u x)) (h : ∀ n,Wide (y n) n) (k : ℕ) :
    ∃ f : Fin k → ∀ n,T n,AlgebraicIndependent ℚ
      (Z u (fun n => Sum.elim (fun p : Fin k × H => y n (f p.1 n) p.2) (x n))) := by
  induction k with
  | zero =>
    let g : (Fin 0 × H) ⊕ A → A := Sum.elim (fun i => Fin.elim0 i.1) id
    have t : Function.Injective g := by
      rintro (⟨i,j⟩|i) (⟨k,l⟩|k) w
      · exact Fin.elim0 i
      · exact Fin.elim0 i
      · exact Fin.elim0 k
      exact congrArg Sum.inr (show i=k from w)
    refine ⟨Fin.elim0,?_⟩
    convert! v.comp g t using 1
    funext z
    rcases z with ⟨i,_⟩|i
    · exact Fin.elim0 i
    rfl
  | succ k ih =>
    obtain ⟨f,b⟩ := ih
    obtain ⟨g,w⟩ := augment l _ y b h
    refine ⟨Fin.cons g f,?_⟩
    convert! w.comp (split k) (split_injective k) using 1
    funext z
    rcases z with ⟨i,j⟩|i
    · cases i using Fin.cases <;> rfl
    rfl

#print axioms copies
end
end SigmaWide
