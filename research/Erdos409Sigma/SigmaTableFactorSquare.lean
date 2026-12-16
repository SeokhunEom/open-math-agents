import SigmaTrackGrowthOrbit

/-! A square divisor can discard the lone prime in a prime times a square. -/

namespace SigmaTableFactor
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}

lemma discard {a b m : ℕ} (p : a.Prime) (h : m^2 ∣ a*b^2) : m ∣ b := by
  induction m using Nat.strong_induction_on generalizing b with
  | h m ih =>
  by_cases z : m=0
  · subst m
    simpa [p.ne_zero] using h
  by_cases d : a ∣ m
  · have r : a ∣ b := by
      apply p.dvd_of_dvd_pow (n:=2)
      apply Nat.dvd_of_mul_dvd_mul_left p.pos
      rw [←sq]
      exact (pow_dvd_pow_of_dvd d 2).trans h
    obtain ⟨v,rfl⟩ := r
    obtain ⟨t,w⟩ := d
    have lt : t < m := by
      have : 0 < t := Nat.pos_of_ne_zero (by rintro rfl;simp [w] at z)
      exact (lt_mul_of_one_lt_left this p.one_lt).trans_eq w.symm
    rw [w] at h ⊢
    rw [mul_pow,mul_pow,mul_left_comm] at h
    exact mul_dvd_mul_left _ (ih t lt (Nat.dvd_of_mul_dvd_mul_left (pow_pos p.pos 2) h))
  exact (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    ((p.coprime_iff_not_dvd.mpr d).symm.pow_left 2 |>.dvd_of_dvd_mul_left h)


#print axioms discard
end
end SigmaTableFactor
