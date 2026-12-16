import SigmaSeparationRational

/-! Cancellation of all poles leaves a strictly proper logarithmic derivative. -/

namespace SigmaSeparation
noncomputable section
open scoped Classical
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : L}
open Finset
variable {D : Derivation K L L} {s y : L}

lemma proper (p q : K[X]) (hp : p≠0) (hq : q≠0)
    (e : p*q ∣ derivative p*q-p*derivative q) :
    derivative p*q-p*derivative q=0 := by
  apply eq_zero_of_dvd_of_degree_lt e
  apply lt_of_le_of_lt (degree_sub_le _ _)
  simp only [degree_mul]
  apply max_lt
  · exact 
      (WithBot.add_lt_add_right (degree_ne_bot.mpr hq) (degree_derivative_lt hp))
  exact 
    (WithBot.add_lt_add_left (degree_ne_bot.mpr hp) (degree_derivative_lt hq))

lemma no_poles {f g p q : K[X]} (hf : Irreducible f)
    (a : ¬ f ∣ p) (b : ¬ f ∣ q)
    (m : f*(derivative p*q-p*derivative q)=g*p*q) :
    g=0 := by
  have hp : p≠0 := fun h => a (h.symm ▸ dvd_zero _)
  have hq : q≠0 := fun h => b (h.symm ▸ dvd_zero _)
  have t : f ∣ g*p*q := ⟨_,m.symm⟩
  obtain ⟨u,rfl⟩ := (hf.prime.dvd_or_dvd
    ((hf.prime.dvd_or_dvd t).resolve_right b)).resolve_right a
  have w : derivative p*q-p*derivative q=u*(p*q) := by
    apply mul_left_cancel₀ hf.ne_zero
    rw [m];ring
  rw [proper p q hp hq (w.symm ▸ dvd_mul_left _ _),mul_zero] at m
  exact mul_right_cancel₀ (mul_ne_zero hp hq) (by rw [←mul_assoc,←m,zero_mul])

#print axioms proper
#print axioms no_poles
end
end SigmaSeparation
