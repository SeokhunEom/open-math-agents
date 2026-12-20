import SigmaEchoDwindles

/-! Uniform bounded exponents and a linear height bound for the correction to a power ratio. -/

namespace SigmaEcho
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (Flow ShortOrder box powers source output Resonance)
open SigmaLookup (Base)
open SigmaDenominators (regular cost mem_regular cost_le cost_pos nat_mem)
open SigmaSum (size size_mul size_sub)
open SigmaExcess (den_eq split_height)
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w : U u} {c d : ℝ} {p : ∀ᶠ i in u,(y i).Prime}
variable {H F : Subfield (U u)} {K : Subring (U u)} {T : ℕ → ℝ}
variable {D : U u → U u}

theorem uniform (l : Tendsto M u atTop) :
    ∃ C : ℝ,1≤ C ∧ ∀ (ε : ℝ) (_ : 0<ε) (a q r y : ℕ → ℕ)
      (H : Subfield (U u)) (D : Derivation ℚ (U u) (U u)) (s : U u),
      Data u M a q r y → Motion H D s a q r y → Control M ε H D → Low u M ε s →
      Response M C ε H D s := by
  by_contra! h
  choose ε p a q r y H D s g m c b n using
    fun i : ℕ => h ((i:ℝ)+1) (by simp)
  have k := dwindles p (fun i => lt_of_not_ge fun e =>
    n i (Response.full (g i) (m i) e))
  obtain ⟨C,hC⟩ := sample l k p (.of_forall g) (.of_forall m) (.of_forall c) (.of_forall b)
  obtain ⟨j,hj⟩ := exists_nat_gt C
  have t : ∀ᶠ i in hyperfilter ℕ,j≤ i := Nat.hyperfilter_le_atTop (eventually_ge_atTop j)
  obtain ⟨i,k,e⟩ := (t.and hC).exists
  exact n i (e.mono (p i).le (hj.le.trans ((Nat.cast_le.mpr k).trans (le_add_of_nonneg_right
    zero_le_one))))

#print axioms uniform
end
end SigmaEcho
