import SigmaQuotaClose

/-! The prime data in one fixed size band meet the hypotheses of every required row. -/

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

lemma Close.window (e : Close u M a q r) (l : Tendsto M u atTop)
    (pa : ∀ᶠ i in u,(a i).Prime) (pq : ∀ᶠ i in u,(q i).Prime) (pr : ∀ᶠ i in u,(r i).Prime)
    (d : ∀ᶠ i in u,a i≠q i ∧ a i≠r i ∧ q i≠r i) (py : ∀ᶠ i in u,(y i).Prime)
    (h : ∀ᶠ i in u,M i≤ y i) (pb : ∀ᶠ i in u,0< b i)
    (k : output (N u a) (N u q) (N u r)=N u b*N u y^2) :
    Window u M a q r y b := by
  refine ⟨⟨py,pq,pr,d.mono fun _ t => t.2.2,e.mono fun _ t => t.1,h,
    narrow l (e.mono fun _ t => t.1) (e.mono fun _ t => t.2.2.2.1),
    narrow l (e.mono fun _ t => t.2.1) (e.mono fun _ t => t.2.2.2.2.1),
    narrow l (e.mono fun _ t => t.2.2.1) (e.mono fun _ t => t.2.2.2.2.2)⟩,pa,pb,k,?_⟩
  intro m n hm hn _
  let s : ℚ := -(m:ℚ)/n
  have w := l.eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
      ((max 4 (SigmaSpin.threshold (s:ℂ)))^(SigmaSpin.level s+1))))
  filter_upwards [w,l.eventually (eventually_gt_atTop 0),e,d] with i big hi p v
  obtain ⟨i₀,i₁,i₂,i₃,i₄,i₅⟩ := p
  have z := degree_le hm hn
  exact SigmaPitch.room big v.1 v.2.1 v.2.2 i₀ i₁ i₂ (weaken hi degree_pos z i₃)
    (weaken hi degree_pos z i₄) (weaken hi degree_pos z i₅)

#print axioms Close.window
end
end SigmaQuota
