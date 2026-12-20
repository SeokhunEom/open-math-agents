import SigmaQuotaRational
import SigmaQuotaRatio

/-! Every normalized row with nonzero rates either earns the prescribed gain or admits a moving correction. -/

namespace SigmaQuota
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta hiding ratio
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
open SigmaContact (source output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaPitch (enlarge Pays)
open SigmaEcho (Response Low Control Data Motion)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}

def Correction (M : ℕ → ℕ) (H : IntermediateField ℚ (U u)) (D : Derivation ℚ (U u) (U u))
    (q r : ℕ → ℕ) (C ε : ℝ) :=
  ∃ m n : ℤ,m.natAbs≤216 ∧ n.natAbs≤216 ∧ (m≠0 ∨ n≠0) ∧
    ∃ x∈H,x≠0 ∧ D x≠0 ∧ D (monomial (N u q) (N u r) m n/x)=0 ∧
      ∀ᶠ i in u,height (x.rep i) ≤ C*(ε*rate M i)

theorem Row.alternative (h : Row H D a q r) (g : Window u M a q r y b)
    (l : Tendsto M u atTop) (j : Uniform u M C) (p : 0<ε) (e : ε<1)
    (f : ∀ z∈H,D z∈H) (n : slope D r≠0) (k : 1+slope D r≠0) :
    Wins M H D ε ∨ Correction M H D q r C ε := by
  by_cases v : Wins M H D ε
  · exact .inl v
  right
  have m := h.critical g l f k e v
  obtain ⟨i,t,hi,ht,o,w,a₀,s,b₀,y₀⟩ :=
    j.2 ε p _ _ _ _ _ _ _ g.toData m (h.control v p.le) (h.slope_low v)
  refine ⟨i,t,hi,ht,o,w,a₀,s,?_,h.corrected s b₀,y₀⟩
  intro x
  rw [x] at b₀
  obtain ⟨z,v₀⟩ := rational_of_zero o ((mul_eq_zero.mp b₀.symm).resolve_right s)
  exact v (h.rational g l e n k (g.ready i t hi ht z) v₀)

#print axioms Correction
#print axioms Row.alternative
end
end SigmaQuota
