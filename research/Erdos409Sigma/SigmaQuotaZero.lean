import SigmaQuotaSubstitute

/-! At zero one can always use the three prime charts and repeat the normalized chart. -/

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

def Earns (M : ℕ → ℕ) (H : IntermediateField ℚ (U u)) (D : Derivation ℚ (U u) (U u)) (ε : ℝ) :=
  ∃ f : Slot → U u,(∀ j,f j∈H) ∧ (∀ j,f j≠0) ∧ (∀ j,ld D (f j)≠0) ∧
    ∀ᶠ i in u,∃ t,ε*rate M i≤ t ∧ Admits f (fun j => ld D (f j)) i t

lemma Wins.earns (h : Wins M H D ε) : Earns M H D ε := by
  obtain ⟨f,b,n,m,h⟩ := h
  refine ⟨f,b,n,m,h.mono fun i j => ?_⟩
  obtain ⟨w,p,d⟩ := j
  exact ⟨w,p.le,d⟩

lemma Row.zero (h : Row H D a q r) (M : ℕ → ℕ) : Earns M H D 0 := by
  let f := enlarge (point (N u q) (N u r) (N u a) (slope D r)) (N u q)
  have eq : (fun j => ld D (f j))=enlarge (ratio (slope D r)) (ld D (N u q)) := by
    funext j
    cases j with
    | none => rfl
    | some j => exact h.rates j
  refine ⟨f,?_,?_,?_,?_⟩
  · rintro (_|j)
    · exact h.mq
    exact SigmaIncline.inner h.mq h.mr h.qnz h.rnz
      (mul_mem h.ma (pow_mem (mul_mem h.mq h.mr) 2)) _ j
  · rintro (_|j)
    · exact h.qnz
    exact SigmaIncline.pnz h.qnz h.rnz h.anz j
  · rintro (_|j)
    · exact h.normed.trans_ne one_ne_zero
    exact (h.rates j).trans_ne (SigmaIncline.rnz _ j)
  rw [eq]
  filter_upwards [SigmaIncline.earned (slope D r) h.good] with i p
  exact ⟨_,by rw [zero_mul];exact height_nonneg _,extend p _ _⟩

#print axioms Earns
#print axioms Wins.earns
#print axioms Row.zero
end
end SigmaQuota
