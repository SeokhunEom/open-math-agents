import SigmaSpinTransfer

/-! Invert the pole to obtain a nonzero invariant vanishing at the prime. -/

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

def Vanishes (u : Ultrafilter ℕ) (y : ℕ → ℕ) (x : U u) :=
  x/N u y∈place u y

lemma van_mem (v : Vanishes u y x) (p : ∀ᶠ i in u,(y i).Prime) :
    x∈place u y := by
  have k := mul_mem (nat_place u y y) (show x/variableAt u y∈place u y from v)
  rwa [mul_div_cancel₀ _ (prime_nz p)] at k

include h in
lemma Sample.fixed (l : Tendsto y u atTop) (i : input u a q r⊆P)
    (m : Vanishes u y (output (N u a) (N u q) (N u r)))
    (v : Vanishes u y (D (output (N u a) (N u q) (N u r)))) :
    ∃ x∈P,x≠0 ∧ D x=0 ∧ Vanishes u y x := by
  have b := h.moving i m (h.transfer l m v)
  push Not at b
  obtain ⟨x,hx,e⟩ := b
  have w := (fixedPart D P).inv_mem hx
  have nz : x≠0 := by rintro rfl;exact e (zero_mem _)
  have n : (x⁻¹)⁻¹∉place u y := by rwa [inv_inv]
  exact ⟨x⁻¹,w.1,inv_ne_zero nz,w.2,fall_mem h.py n (valuation h.py e)⟩

#print axioms van_mem
#print axioms Sample.fixed
end
end SigmaSpin
