import SigmaFlatCoverCover
import SigmaFlatCoverExponent

/-! Use each record as a linear form on the finite dimensional space of bounded individual degrees. -/

namespace SigmaFlatCover
noncomputable section
open Finset Filter Module MvPolynomial
open scoped Classical
open SigmaSaving (entries Margin Equation initial states representatives agree present four)
open SigmaSieve (Chain)
open SigmaPaint (point)
variable {I : Type} {m d K L M D : ℕ}

abbrev Tests (m d : ℕ) := ↥(restrictDegree (Option (Fin m)) ℚ d)
def size (m d : ℕ) := finrank ℚ (Tests m d)
def lengthBound (m d L : ℕ) := 2^(limit L (size m d)+1)

def evaluation (m d : ℕ) (q a : I → ℕ → ℕ) (i : I) : Tests m d →ₗ[ℚ] ℚ :=
  (aeval (point (entries m (q i) (a i)))).toLinearMap.comp (Submodule.subtype _)

lemma group [Fintype I] (q a : I → ℕ → ℕ) (l : 0 < L)
    (h : SigmaPeel.Captures (fun T => M^K ≤ T.card^(K+1)) (SigmaSaving.valid m d)
      (SigmaSaving.hits m q a) L univ) :
    ∃ W : Finset (Tests m d),W.card ≤ lengthBound m d L ∧ 0 ∉ W ∧
      (Uncovered (evaluation m d q a) univ W).card < threshold M K*(2*L)^size m d := by
  apply cover l (Nat.succ_pos _)
  intro T t r
  obtain ⟨x,⟨e,v⟩,c⟩ := h T t (trigger r)
  refine ⟨⟨x,v⟩,fun y => e (congrArg Subtype.val y),?_⟩
  have w : cut (evaluation m d q a) T ⟨x,v⟩=T.filter (SigmaSaving.hits m q a x) := by
    ext i
    simp only [cut,mem_filter]
    rfl
  rw [w]
  exact c

#print axioms group
end
end SigmaFlatCover
