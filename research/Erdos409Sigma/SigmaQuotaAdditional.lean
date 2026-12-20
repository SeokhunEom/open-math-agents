import SigmaQuotaOffer

/-! An extra chart earns the height of its logarithmic rate after paying its support cost. -/

namespace SigmaQuota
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
open SigmaContact (source output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaPitch (enlarge Pays)
open SigmaEcho (Response Low Control Data Motion)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}

lemma extend {J : Type} {f g : J → U u} {i : ℕ} {v : ℝ}
    (e : Admits f g i v) (x z : U u) :
    Admits (enlarge f x) (enlarge g z) i v := by
  obtain ⟨p,m,h⟩ := e
  refine ⟨p,m,fun u => ?_⟩
  obtain ⟨j,j₀⟩ := h u
  exact ⟨some j,j₀⟩

lemma additional (h : ∀ᶠ n in u,Split (q n) (r n) (a n)) (n : x≠0) (s z : U u) :
    ∀ᶠ i in u,Admits (enlarge (point (N u q) (N u r) (N u a) s) x)
      (enlarge (ratio s) z) i (height (z.rep i)-SigmaUltralog.cost (x.rep i)) := by
  filter_upwards [h,eventually_all.mpr (lift_options s q r a),away n] with i g l k
  refine ⟨_,(SigmaIncline.earn_mean (z.rep i)).sub (fee_mean k),fun v => ?_⟩
  rcases le_total 0 (log (v.abv (z.rep i))) with t|t
  · refine ⟨none,?_⟩
    rw [enlarge,enlarge,SigmaIncline.earn,max_eq_left t,sub_add_cancel]
  obtain ⟨j,e⟩ := local_price g (s.rep i) v
  refine ⟨some j,?_⟩
  rw [enlarge,enlarge,(l j).1,(l j).2,SigmaIncline.earn,max_eq_right t]
  exact (add_le_add_left ((sub_nonpos.mpr (fee_nn _ _)).trans
    (le_max_right _ _ : 0≤ SigmaIncline.earn (s.rep i) v)) _).trans e

#print axioms extend
#print axioms additional
end
end SigmaQuota
