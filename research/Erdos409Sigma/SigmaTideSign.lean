import SigmaTideMotion

/-! Orienting integral factors by their sign at a nearby integer is stable in a root-free disk. -/

namespace SigmaTide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {P Q R A B F G : ℤ[X]} {z w : ℂ} {r s : ℝ} {t u : ℤ} {k j n m : ℕ}

def realPoly (P : ℤ[X]) := P.map (Int.castRingHom ℝ)

lemma real_int (P : ℤ[X]) (t : ℤ) : (realPoly P).eval (t:ℝ)=((eval t P:ℤ):ℝ) :=
  eval_map_apply (Int.castRingHom ℝ) _

lemma real_complex (P : ℤ[X]) (x : ℝ) :
    value (x:ℂ) P=(((realPoly P).eval x:ℝ):ℂ) := by
  have h := Polynomial.eval_map_apply (p:=realPoly P) Complex.ofRealHom x
  have g : Complex.ofRealHom.comp (Int.castRingHom ℝ)=Int.castRingHom ℂ := by ext; simp
  unfold realPoly at h
  rw [Polynomial.map_map,g,eval_map] at h
  exact h

lemma Safe.pos (h : Safe P t r) (b : |(t:ℝ)-u|≤ r) (e : 0< eval t P) : 0< eval u P := by
  by_contra! v
  let F := realPoly P
  have a : 0<(eval (t:ℝ) F) := by rw [real_int];exact_mod_cast e
  have y : (eval (u:ℝ) F)≤0 := by rw [real_int];exact_mod_cast v
  have f (x : ℝ) (p : |(t:ℝ)-x|≤ r) (w : F.eval x=0) : False := by
    apply h x
    · rw [←Complex.ofReal_intCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact p
    rw [real_complex,w,Complex.ofReal_zero]
  rcases le_total (t:ℝ) u with c|c
  · obtain ⟨x,⟨j,k⟩,s⟩ := intermediate_value_Icc' c F.continuous.continuousOn
      (show (0:ℝ)∈Set.Icc (eval (u:ℝ) F) (eval (t:ℝ) F) from ⟨y,a.le⟩)
    exact f x (abs_le.mpr (by constructor <;> linarith [abs_le.mp b])) s
  obtain ⟨x,⟨j,k⟩,s⟩ := intermediate_value_Icc c F.continuous.continuousOn
    (show (0:ℝ)∈Set.Icc (eval (u:ℝ) F) (eval (t:ℝ) F) from ⟨y,a.le⟩)
  exact f x (abs_le.mpr (by constructor <;> linarith [abs_le.mp b])) s

#print axioms realPoly
#print axioms real_int
#print axioms real_complex
#print axioms Safe.pos
end
end SigmaTide
