import SigmaLogarithmChain

/-! Divisibility at the third prime would force a constant bracket ratio. -/

namespace SigmaLogarithm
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaPlace
open Polynomial
variable {P₁ Q₁ : Partial l} {v g h : U u}
open SigmaBranch (flow flow_a flow_q zeroAt clear_third contains)
open SigmaRecover (motion weight)
open SigmaJacobianPlane (coord eval_coord)
open SigmaDouble

lemma scale (h : x/variableAt u z∈place u z) (p : ∀ᶠ i in u,(z i).Prime) :
    ∀ᶠ i in u, (z i:ℚ)*(x/variableAt u z).rep i=x.rep i ∧
      ((x/variableAt u z).rep i).den=(x.rep i).den := by
  have j : variableAt u z*(x/variableAt u z)=x := mul_div_cancel₀ _ (prime_nz p)
  have e : variableAt u z * liftQ u (x/variableAt u z).rep=liftQ u x.rep := by
    simp only [mk_rep]
    exact j
  rw [variableAt,←map_mul] at e
  filter_upwards [mk_eq_mk.mp e,mem_place.mp h] with i a t
  change (z i:ℚ)*(x/variableAt u z).rep i=x.rep i at a
  refine ⟨a,?_⟩
  have b : SigmaSharp.cut (z i) ((x/variableAt u z).rep i)=1 := t.gcd_eq_one
  exact (reduce_den _ _).trans (by rw [a,b,mul_one])

lemma scaled (j : Walk a q r b z c P Q) (n : near u N q)
    (t : area P Q r z q/variableAt u z∈place u z) :
    area P Q r z q/variableAt u z∈constants l := by
  by_cases p : area P Q r z q=0
  · rw [p,zero_div];exact zero_mem _
  have s : variableAt u q∈belongs l a q := source_mem l a q false
  have k := coord_mem j.basis j.next j.next' s
  rw [eval_coord] at k
  change area P Q r z q∈belongs l a q at k
  apply j.small (div_mem k j.next')
  filter_upwards [j.toPatch.estimates j.next' s p,n.logarithm,
    scale t (j.step'.mono fun _ m => m.dst.qp),j.step',
    (rate_top l).eventually (eventually_gt_atTop 0),
    mk_ne_zero.mp (show liftQ u (area P Q r z q).rep≠0 by rwa [mk_rep])] with i e v h m a b
  have g := divide_num h.1 h.2 m.dst.qp.pos b
  rw [height_log,h.2]
  cases le_total ((area P Q r z q / variableAt u z).rep i).num.natAbs ((area P Q r z q).rep i).den with
  | inl r => rw [max_eq_right r];exact e.1
  | inr r =>
    rw [max_eq_left r]
    unfold rate at v e a ⊢
    linarith only [g,e.2,v,a]

#print axioms scale
#print axioms scaled
end
end SigmaLogarithm
