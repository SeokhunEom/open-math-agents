import SigmaInclineLinear

/-! Each affine dependence with an uncancelled pivot contributes one prime to the common bound. -/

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
variable {z : A → U u} {x : I → U u} {f g : I → J → U u}
variable {D : A ⊕ I → Derivation ℚ (U u) (U u)}
variable [LinearOrder I]
variable {R B : I → U u}
variable {Q W C : I → ℕ → ℕ}

omit [Fintype I] [Fintype A] in
lemma slope_affine (ax : Coordinates (Sum.elim z x) D)
    (b : ∀ i,R i≠0) {c d : I → U u}
    (pc : ∀ i,c i∈cl (prior z x i)) (pd : ∀ i,d i∈cl (prior z x i))
    (h : ∀ i,R i=c i*x i+d i) (i : I) :
    slope D x R i*R i=c i*x i := by
  have e : D (.inr i) (x i)=1 := by
    simpa only [Sum.elim_inr,↓reduceIte] using ax.dual (.inr i) (.inr i)
  have j : D (.inr i) (R i)=c i := by
    rw [h i,map_add,Derivation.leibniz, SigmaCargo.constant ax pc i i le_rfl,
      SigmaCargo.constant ax pd i i le_rfl,e,smul_eq_mul,smul_eq_mul]
    ring
  rw [slope,ld,j,mul_assoc,div_mul_cancel₀ _ (b _),mul_comm]

theorem affine (l : Tendsto H u atTop)
    (ax : Coordinates (Sum.elim z x) D)
    (q : ∀ j,Sum.elim z x j ∈ small l)
    (h : Layer z x R B)
    (e : ∀ i,x i=N u (Q i)) (w : ∀ i,R i=N u (W i)) (b : ∀ i,B i=N u (C i))
    (p : ∀ i,∀ᶠ n in u,Split (Q i n) (W i n) (C i n))
    {c d : I → U u} (pc : ∀ i,c i∈cl (prior z x i)) (pd : ∀ i,d i∈cl (prior z x i))
    (lin : ∀ i,R i=c i*x i+d i) (np : ∀ i,c i≠0)
    (free : ∀ i,∀ᶠ n in u,¬Q i n ∣ ((c i).rep n).den) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ n in u,(∑ i,log (Q i n:ℝ)) ≤
      (∑ j,SigmaUltralog.cost ((z j).rep n)) + charge ℚ ℚ + ε*H n := by
  have a (i : I) : ∀ᶠ n in u,log (Q i n:ℝ) ≤ height ((slope D x R i).rep n) := by
    have v := slope_affine ax h.rne pc pd lin i
    rw [w i,e i] at v
    filter_upwards [affine_rel v,away (np i),free i,p i] with n t j k hp
    exact weight hp t j k
  filter_upwards [slope_bound l ax q h e w b p ep,eventually_all.mpr a] with n hi lo
  exact (sum_le_sum fun i _ => lo i).trans hi

lemma outside {N Q : ℕ → ℕ} {v : U u} (l : Tendsto N u atTop) (h : v∈SigmaTables.constants l)
    (q : ¬Small u N SigmaTables.plain Q) :
    ∀ᶠ n in u,¬Q n∣(v.rep n).den := by
  by_contra bad
  have d := Ultrafilter.frequently_iff_eventually.mp (show ∃ᶠ n in u,Q n∣(v.rep n).den from bad)
  exact q ((SigmaTables.fixed h).dvd d (.of_forall fun _ => Rat.den_pos _)).1

#print axioms slope_affine
#print axioms affine
#print axioms outside
end
end SigmaIncline
