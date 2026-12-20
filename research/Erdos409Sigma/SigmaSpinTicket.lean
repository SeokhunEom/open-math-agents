import SigmaSpinPole

/-! For a rational slope a large square at the output gives either a regular derivative or a pole on a unit. -/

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
open SigmaRank (ld ld_pow ld_div)

include h

theorem Sample.critical (l : Tendsto y u atTop) (i : input u a q r⊆P)
    (bound : P≤ small (rate_top l))
    (m : Vanishes u y (output (N u a) (N u q) (N u r)))
    (v : Vanishes u y (D (output (N u a) (N u q) (N u r)))) :
    ∃ w∈P, invertible u y w ∧ ld D w∉place u y := by
  obtain ⟨z,s,k,d,t⟩ := h.fixed l i m v
  obtain ⟨x,b,g,e⟩ := h.transverse l m
  have a₀ : x≠0 := by
    rintro rfl
    apply e
    unfold Vanishes
    rw [map_zero,zero_div]
    exact zero_mem _
  have w := within i b
  obtain ⟨m,n,p,r⟩ := paired h.py l a₀ k g t (bound w) (bound s)
  exact ⟨x^m/z^n,P.div_mem (P.pow_mem w _) (P.pow_mem s _),r,pole h.py l p a₀ k g e d⟩

theorem Sample.ticket (l : Tendsto y u atTop) (i : input u a q r⊆P)
    (bound : P≤ small (rate_top l))
    (m : output (N u a) (N u q) (N u r)=N u b*N u y^2) :
    ld D (N u b*N u y^2)∉place u y ∧ ¬Vanishes u y (D (N u b*N u y^2)) ∨
    ∃ w∈P, invertible u y w ∧ ld D w∉place u y := by
  have n : N u y≠0 := prime_nz h.py
  have v : Vanishes u y (N u b*N u y^2) := by
    unfold Vanishes
    rw [pow_two,←mul_assoc,mul_div_cancel_right₀ _ n]
    exact mul_mem (nat_place ..) (nat_place ..)
  by_cases e : Vanishes u y (D (N u b*N u y^2))
  · rw [←m] at e v
    exact .inr (h.critical l i bound v e)
  left
  refine ⟨?_,e⟩
  have k : N u b*N u y^2≠0 := by
    intro g
    rw [g,map_zero] at e
    exact e (by unfold Vanishes;rw [zero_div];exact zero_mem _)
  intro g
  have z := mul_mem g (show N u b*N u y^2/N u y∈place u y from v)
  rw [ld,←mul_div_assoc,div_mul_cancel₀ _ k] at z
  exact e z

#print axioms Sample.critical
#print axioms Sample.ticket
end
end SigmaSpin
