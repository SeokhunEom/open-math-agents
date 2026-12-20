import SigmaSpinOrder
import SigmaRankAll

/-! Match the zero of a test function to a constant zero and retain the entire logarithmic pole. -/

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

lemma paired (p : ∀ᶠ i in u,(y i).Prime) (l : Tendsto y u atTop)
    (e : x≠0) (k : z≠0) (v : Vanishes u y x) (g : Vanishes u y z)
    (hx : x∈small (rate_top l)) (hz : z∈small (rate_top l)) :
    ∃ m n : ℕ,0< m ∧ invertible u y (x^m/z^n) := by
  obtain ⟨n,_,u₁,r,d⟩ := order p l hx v e
  obtain ⟨m,b,u₂,s,f⟩ := order p l hz g k
  refine ⟨m,n,b,?_⟩
  have t : N u y≠0 := prime_nz p
  rw [d,f,mul_pow,mul_pow,←pow_mul,←pow_mul,mul_comm n m,
    mul_div_mul_left _ _ (pow_ne_zero _ t)]
  exact unit_div (unit_pow r m) (unit_pow s n)

lemma pole (p : ∀ᶠ i in u,(y i).Prime) (l : Tendsto y u atTop)
    (b : 0< m) (e : x≠0) (k : z≠0) (v : Vanishes u y x)
    (g : ¬Vanishes u y (D x)) (d : D z=0) :
    ld D (x^m/z^n)∉place u y := by
  rw [ld_div D (pow_ne_zero _ k) (pow_ne_zero _ e),ld_pow D e,ld_pow D k,
    show ld D z=0 by rw [ld,d,zero_div],mul_zero,sub_zero]
  have a : ((m:U u))⁻¹∈place u y := by
    simpa only [Rat.cast_inv,Rat.cast_natCast] using mapped_scalar p l ((m:ℚ)⁻¹)
  intro h
  have t : (m:U u)≠0 := Nat.cast_ne_zero.mpr b.ne'
  have j := mul_mem (mul_mem a h) (show x/N u y∈place u y from v)
  rw [inv_mul_cancel_left₀ t,ld,←mul_div_assoc,div_mul_cancel₀ _ e] at j
  exact g j

#print axioms paired
#print axioms pole
end
end SigmaSpin
