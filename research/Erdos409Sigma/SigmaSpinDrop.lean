import SigmaSpinConstantZero

/-! Division by the chosen prime reduces the numerator budget on its own logarithmic scale. -/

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

lemma savings (p₀ : ∀ᶠ i in u,(r i).Prime) (n : x≠0) (h : x⁻¹∉place u r) :
    ∀ᶠ i in u,0 ≤ log ((x/variableAt u r).rep i).num.natAbs ∧
      log ((x/variableAt u r).rep i).num.natAbs ≤ log (x.rep i).num.natAbs-SigmaLookup.rate r i := by
  let y := x/variableAt u r
  have g : variableAt u r * y=x := mul_div_cancel₀ _ (prime_nz p₀)
  have z : y≠0 := div_ne_zero n (prime_nz p₀)
  rw [←mk_rep y,←mk_rep x,variableAt,←map_mul] at g
  have e := mk_eq_mk.mp g
  filter_upwards [e,SigmaPlace.fall p₀ h,p₀,
      mk_ne_zero.mp (show liftQ u x.rep≠0 by rwa [mk_rep]),
      mk_ne_zero.mp (show liftQ u y.rep≠0 by rwa [mk_rep])] with i t v w k p
  have g : 1 ≤ (y.rep i).num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr p)
  refine ⟨Real.log_nonneg (by exact_mod_cast g),?_⟩
  exact drop (X:=x.rep i) (Y:=y.rep i) (p:=r i) t v w.pos k

lemma lighter (p₀ : ∀ᶠ i in u,(r i).Prime) (l : Tendsto r u atTop) (n : x≠0) (h : x⁻¹∉place u r)
    (w : weight u r x m) : 0 < m ∧ weight u r (x/variableAt u r) (m-1) := by
  have e := savings p₀ n h
  have a : 0 < m := by
    obtain ⟨i,⟨b,c⟩,d,g⟩ := (e.and (w.and ((rate_top l).eventually (eventually_gt_atTop 0)))).exists
    by_contra! t
    rw [Nat.eq_zero_of_le_zero t,Nat.cast_zero,zero_mul] at d
    linarith only [b,c,d,g]
  refine ⟨a,?_⟩
  filter_upwards [e,w] with i v t
  rw [Nat.cast_sub a,Nat.cast_one,sub_mul,one_mul]
  exact v.2.trans (sub_le_sub t le_rfl)

#print axioms savings
#print axioms lighter
end
end SigmaSpin
