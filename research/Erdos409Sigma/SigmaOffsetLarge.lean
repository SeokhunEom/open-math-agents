import SigmaOffsetObstruct

/-! Every four transitions in the full quintic box contain a gap whose 2048th power exceeds the level. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
open SigmaAffineLift.Change
variable {R a b : ℤ} {K i N : ℕ} {U V : ℕ → ℤ} {L : ℕ → Change} {A₀ Q₀ : ℕ → ℕ}
set_option exponentiation.threshold 5000
variable {x₀ c s : ℤ} {j k : ℕ} {f g : Fin 4 → ℤ}

theorem four_steps (h : Quintic N 4 A₀ Q₀) (p : 8 ≤ R) (z : R^2048 ≤ (N:ℤ)) :
    ∃ i < 4, R < |(Q₀ (i+1):ℤ)-Q₀ i| := by
  by_contra! v
  have l := h.toPath (L:=fun j => shift (Q₀ j) (Q₀ (j+1))) p z
    (fun j b => shift_link p (v j b))
  exact obstruct l v

theorem large (h : Quintic N 4 A₀ Q₀) (z : (8:ℤ)^2048 ≤ (N:ℤ)) :
    ∃ i < 4, (N:ℤ) < |(Q₀ (i+1):ℤ)-Q₀ i|^2048 := by
  by_contra! e
  let d : ℕ → ℤ := fun i => |(Q₀ (i+1):ℤ)-Q₀ i|
  obtain ⟨i,hi,v⟩ := exists_max_image (range 4) d (nonempty_range_iff.mpr (by decide))
  have x : (max 8 (d i))^2048 ≤ (N:ℤ) := by
    by_cases t : 8 ≤ d i
    · rw [max_eq_right t]
      exact e i (mem_range.mp hi)
    rw [max_eq_left (le_of_not_ge t)]
    exact z
  obtain ⟨j,hj,w⟩ := four_steps h (le_max_left _ _) x
  exact w.not_ge ((v j (mem_range.mpr hj)).trans (le_max_right _ _))

#print axioms four_steps
#print axioms large
end
end SigmaOffset
