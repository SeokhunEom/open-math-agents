import SigmaAffinePath

/-! The degree remains constant. A single margin at any index therefore suffices. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}
variable {e : Change}
open Change
set_option exponentiation.threshold 5000
variable {t w : ℚ}
variable {A B : ℚ[X]} {l' : ℚ}
variable {D : ℚ[X]} {m n : ℚ}
variable {K i j : ℕ} {U V' : ℕ → ℤ} {L : ℕ → Change} {F : ℕ → ℚ[X]} {G : ℕ → ℚ}
variable (h : Track K R U V' F G)
include h

lemma Track.point (a : i ≤ K) : (F i).eval (U i:ℚ)=(V' i:ℚ) := by
  obtain ⟨x,f,p,b⟩ := h.chart i a
  rw [b,p.point]

lemma Track.positive (a : i ≤ K) : 0 < (F i).natDegree := by
  obtain ⟨x,f,p,b⟩ := h.chart i a
  rw [b]
  exact p.positive (h.sample i a).coef

lemma Track.degree (a : i ≤ K) : (F i).natDegree=(F 0).natDegree := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact ((h.fits i a).degree (h.ne i a) (h.positive (by omega : i ≤ K))
      (h.positive a)).trans (ih (by omega))

lemma Track.upper (a : i ≤ K) : (F i).natDegree ≤ 3 := by
  obtain ⟨x,f,p,b⟩ := h.chart i a
  rw [b,p.graph_deg]
  exact cubic_deg _

lemma Track.margin (a : i ≤ K) (t : R^600*V' i ≤ U i^3) :
    (F 0).natDegree ≤ 2 := by
  obtain ⟨x,f,p,b⟩ := h.chart i a
  have l := h.sample i a
  rw [←h.degree a,b,p.graph_deg]
  exact p.deg l.base (le_trans (by decide) l.coef3) t

#print axioms Track.point
#print axioms Track.positive
#print axioms Track.degree
#print axioms Track.upper
#print axioms Track.margin
end
end SigmaAffineLift
