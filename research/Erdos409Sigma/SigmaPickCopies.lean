import SigmaPickAugment

/-! Iterate the avoidance construction to obtain any prescribed number of independent rows over the same parameters. -/

namespace SigmaPick
noncomputable section
open Finset Filter MvPolynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {T : ℕ → Type} {H A : Type}
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog SigmaVojta
open SigmaPaint (Sparse point)
variable [Finite H] [Finite A] [∀ n,Fintype (T n)] [∀ n,Nonempty (T n)]

def split (k : ℕ) : (Fin (k+1) × H) ⊕ A → H ⊕ (Fin k × H) ⊕ A :=
  Sum.elim (fun p => Fin.cases (.inl p.2) (fun i => .inr (.inl (i,p.2))) p.1)
    (fun j => .inr (.inr j))

omit [Finite A] [Finite H] in
lemma split_injective (k : ℕ) : Function.Injective (split (H:=H) (A:=A) k) := by
  let undo : H ⊕ (Fin k × H) ⊕ A → (Fin (k+1) × H) ⊕ A :=
    Sum.elim (fun j => .inl (0,j)) (Sum.elim (fun p => .inl (p.1.succ,p.2)) Sum.inr)
  have h : Function.LeftInverse undo (split k) := by
    rintro (⟨i,j⟩|a)
    · cases i using Fin.cases <;> rfl
    rfl
  exact h.injective

theorem copies (l : Tendsto (fun n : ℕ => n) u atTop)
    (x : ℕ → A → ℕ) (y : ∀ n,T n → H → ℕ)
    (v : AlgebraicIndependent ℚ (Z u x)) (h : ∀ n,Sparse (y n) n 2) (k : ℕ) :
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

#print axioms split_injective
#print axioms copies
end
end SigmaPick
