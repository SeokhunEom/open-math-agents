import SigmaCoarseClosed

/-! Rational representatives modulo the p-adic integers. -/

namespace SigmaCoarse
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}

open scoped Padic

lemma digit {x : ℚ} (h : padicNorm p x≤1) (n : ℕ) :
    ∃ j : ℕ,j< p^n ∧ padicNorm p (x-j) ≤ ((p:ℚ)^n)⁻¹ := by
  let y : ℤ_[p] := ⟨x,by rw [Padic.eq_padicNorm];exact_mod_cast h⟩
  refine ⟨_,PadicInt.appr_lt y n,?_⟩
  have m := (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr (PadicInt.appr_spec n y)
  rw [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_natCast,
    show (y:ℚ_[p])=(x:ℚ_[p]) from rfl,←Rat.cast_natCast,←Rat.cast_sub,Padic.eq_padicNorm,
    zpow_neg,zpow_natCast] at m
  rw [←Rat.cast_le (K:=ℝ),Rat.cast_inv,Rat.cast_pow,Rat.cast_natCast]
  exact m

lemma nearby {x : ℚ} {n : ℕ} (h : padicNorm p x ≤ (p:ℚ)^n) :
    ∃ j : ℕ,j < p^n ∧ padicNorm p (x-j/(p:ℚ)^n) ≤ 1 := by
  have s := positive p n
  have a : padicNorm p (x*(p:ℚ)^n)≤1 := by
    rw [padicNorm.mul,power,←div_eq_mul_inv]
    exact (div_le_one s).mpr h
  obtain ⟨j,u,b⟩ := digit a n
  refine ⟨j,u,?_⟩
  rw [←mul_div_cancel_right₀ x s.ne',←sub_div,padicNorm.div,power]
  exact (div_le_one (inv_pos.mpr s)).mpr b

#print axioms digit
#print axioms nearby
end
end SigmaCoarse
