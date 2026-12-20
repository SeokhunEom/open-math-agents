import SigmaInclineEarn

/-! Combine independently chosen gains for all columns, charging each parameter only on its support. -/

namespace SigmaIncline
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaVolumeModel
open SigmaTri (cl prior)
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {a q r : ℕ} {s : ℚ}
variable {I A J : Type} [Fintype I] [Fintype A]

def join {K : Type} (x : A → K) (f : I → J → K) (c : I → J) :=
  Sum.elim x (fun i => f i (c i))

def vol {K : Type} [CommMonoid K] (g : I → J → K) (c : I → J) := ∏ i,g i (c i)

lemma fees (f : A ⊕ I → ℚ) (v : Place ℚ) :
    penalty v f ≤ (∑ j,fee (f (.inl j)) v) + ∑ i,fee (f (.inr i)) v := by
  have z := (Fintype.sum_sum_type (fun j => fee (f j) v))
  rw [←z]
  by_cases ok : ∀ i,v.abv (f i)=1
  · rw [penalty_of_unit ok]
    exact sum_nonneg fun _ _ => fee_nn ..
  rw [penalty_of_nonunit ok]
  obtain ⟨i,p⟩ := not_forall.mp ok
  exact (fee_eq p).symm.le.trans
    (single_le_sum (f:=fun i => fee (f i) v) (fun _ _ => fee_nn ..) (mem_univ i))

variable {z : A → ℚ} {f g : I → J → ℚ} {p : I → Place ℚ → ℝ} {r₀ : I → ℝ}

lemma combine (ng : ∀ i j,g i j≠0)
    (h : ∀ i v,∃ t,p i v + fee (f i t) v ≤ log (v.abv (g i t)))
    (v : Place ℚ) :
    ∃ c : I → J,(∑ i,p i v) - (∑ j,fee (z j) v) ≤
      log (v.abv (vol g c)) - penalty v (join z f c) := by
  choose c e using fun i => h i v
  refine ⟨c,?_⟩
  have b := fees (join z f c) v
  simp only [join,Sum.elim_inl,Sum.elim_inr] at b
  have a := sum_le_sum (s:=univ) fun i _ => e i
  rw [sum_add_distrib] at a
  rw [vol,map_prod,Real.log_prod (fun i _ => (v.abv.pos (ng i (c i))).ne')]
  unfold join
  linarith only [a,b]

theorem total [Finite J] (nz : ∀ j,z j≠0) (nf : ∀ i j,f i j≠0) (ng : ∀ i j,g i j≠0)
    (m : ∀ i,HasMean (p i) (r₀ i))
    (h : ∀ i v,∃ t,p i v + fee (f i t) v ≤ log (v.abv (g i t)))
    {L : ℝ} (b : ∀ sel : Place ℚ → I → J,∑ᶠ v : Place ℚ,v.weight *
      (log (v.abv (vol g (sel v))) - penalty v (join z f (sel v))) ≤ L) :
    (∑ i,r₀ i) - (∑ j,SigmaUltralog.cost (z j)) ≤ L := by
  choose sel e using combine (z:=z) ng h
  have n (t : I → J) (j) : join z f t j≠0 := by
    rcases j with j|i
    · exact nz j
    exact nf i _
  have right : HasMean (fun v : Place ℚ =>
      log (v.abv (vol g (sel v))) - penalty v (join z f (sel v)))
      (∑ᶠ v : Place ℚ,v.weight *
      (log (v.abv (vol g (sel v))) - penalty v (join z f (sel v)))) :=
    ⟨(finiteSupport_log _ sel).sub (finiteSupport_penalty n sel),rfl⟩
  exact (((hasMean_sum (s:=univ) (f:=p) (m:=r₀) (fun i _ => m i)).sub
    (hasMean_sum (s:=univ) (f:=fun j => fee (z j)) (fun j _ => fee_mean (nz j)))).le right e).trans (b sel)

#print axioms fees
#print axioms combine
#print axioms total
end
end SigmaIncline
