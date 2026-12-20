import SigmaPadGuard

/-! Convert a modular guard back to the original coordinates. -/

namespace SigmaPad
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}
open SigmaPeak
variable {V : (I → ℚ) → Prop} {w : I → ℚ} {s : Finset I}

variable {W : (Cube I → ℚ) → Prop} {X Y : I → ℚ} {t : ℕ}

def evaluate (C : I → I → ℚ) (X : I → ℚ) := fun i => form (C i) X

lemma map_eval (C : I → I → ℚ) (e X : I → ℚ) :
    form (combine e C) X=form e (evaluate C X) := compose e C X

omit [Fact p.Prime] in
theorem Guard.back {C : I → I → ℚ}
    (h : Guard p (pushRows W (third C)) X (combine o C) (combine a C) (combine q C) Y) :
    Guard p W (evaluate C X) o a q (evaluate C Y) := by
  obtain ⟨T,c,d,f,v,g⟩ := h
  refine ⟨fun e => T (combine e C),c,d,f,fun e y => ?_,?_⟩
  · rw [←map_eval,←map_eval]
    exact v _ y
  intro x y b r u w s t₀ z
  apply g (combine x C) (combine y C) (combine b C) (combine r C) u w
  · rwa [map_eval]
  · rwa [map_eval]
  exact ⟨_,z,eq_map _ _ _ _ _ _⟩

#print axioms map_eval
#print axioms Guard.back
end
end SigmaPad
