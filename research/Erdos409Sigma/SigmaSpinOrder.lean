import SigmaSpinDrop
import SigmaSpinTransverse

/-! Integral elements of bounded height have finite integral order at the varying prime. -/

namespace SigmaSpin
noncomputable section
open SigmaContact Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog SigmaVojta
open scoped Classical
open SigmaPlace
open SigmaGenericPair (variableAt)
open SigmaLookup (rate rate_top)
open SigmaLocalization (weight drop weigh valuation)
open Real (log)
variable {u : Ultrafilter ℕ} {s : ℚ} {V a q r y b : ℕ → ℕ}
variable {x z w : U u} {m n : ℕ} {P : Subfield (U u)} {D : Derivation ℚ (U u) (U u)}
variable (h : Sample u D s a q r y)

lemma peel (p : ∀ᶠ i in u,(y i).Prime) (l : Tendsto y u atTop)
    (w : weight u y x n) (t : x∈place u y) (e : x≠0) :
    ∃ k : ℕ, ∃ z, invertible u y z ∧ x=N u y^k*z := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases b : x⁻¹∈place u y
    · exact ⟨0,x,⟨e,t,b⟩,by simp⟩
    obtain ⟨q,s⟩ := lighter p l e b w
    obtain ⟨k,z,g,h⟩ := ih (n-1) (by omega) s (fall_mem p b t) (div_ne_zero e (prime_nz p))
    refine ⟨k+1,z,g,?_⟩
    rw [pow_succ',mul_assoc,←h]
    exact (mul_div_cancel₀ x (prime_nz p)).symm

lemma order (p : ∀ᶠ i in u,(y i).Prime) (l : Tendsto y u atTop)
    (w : x∈small (rate_top l)) (t : Vanishes u y x) (e : x≠0) :
    ∃ k : ℕ,0< k ∧ ∃ z, invertible u y z ∧ x=N u y^k*z := by
  obtain ⟨_,g⟩ := weigh l w
  obtain ⟨k,z,v,d⟩ := peel p l g (van_mem t p) e
  refine ⟨k,?_,z,v,d⟩
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,pow_zero,one_mul] at d
  subst x
  exact v.residue p t

lemma unit_pow (v : invertible u y x) (n : ℕ) : invertible u y (x^n) :=
  ⟨pow_ne_zero _ v.1,pow_mem v.2.1 _,by rw [←inv_pow]; exact pow_mem v.2.2 _⟩

lemma unit_div (v : invertible u y x) (g : invertible u y z) : invertible u y (x/z) := by
  rw [div_eq_mul_inv]
  exact v.mul ⟨inv_ne_zero g.1,g.2.2,by rw [inv_inv];exact g.2.1⟩

#print axioms peel
#print axioms order
#print axioms unit_pow
#print axioms unit_div
end
end SigmaSpin
