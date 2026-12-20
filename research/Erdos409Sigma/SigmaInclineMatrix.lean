import SigmaInclineSum

/-! A triangular family of logarithmic derivatives, with no restriction on the rational charts. -/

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

def Along (D : A ⊕ I → Derivation ℚ (U u) (U u)) (x : I → U u) (f g : I → J → U u) :=
  ∀ i j, j≤ i → ∀ t,ld (D (.inr i)) (f j t)=g j t*ld (D (.inr i)) (x j)

lemma ordinary_eval (ax : Coordinates (Sum.elim z x) D)
    (nf : ∀ i t,f i t≠0) (h : Along D x f g) (c : I → J) :
    ordinary D (join z f c)=∏ j,g j (c j)/x j*f j (c j) := by
  unfold ordinary
  convert! SigmaTri.block (I:=I) (H:=A) (w:=fun j => g j (c j)/x j*f j (c j))
    (Matrix.of fun i j => D i (join z f c j)) ?_ ?_ ?_ using 3
  · intro i j
    simpa only [Matrix.of_apply,join,Sum.inl.injEq,Sum.elim_inl] using! ax.dual (.inl i) (.inl j)
  · intro i j
    simpa only [Matrix.of_apply,join,Sum.elim_inl,reduceCtorEq,↓reduceIte] using! ax.dual (.inr i) (.inl j)
  intro i j e
  have m := h i j e (c j)
  have a : D (.inr i) (x j)=if i=j then 1 else 0 := by
    simpa only [Sum.inr.injEq,Sum.elim_inr] using ax.dual (.inr i) (.inr j)
  have r := (div_eq_iff (nf j (c j))).mp m
  change D (.inr i) (f j (c j))=if i=j then g j (c j)/x j*f j (c j) else 0
  rw [r,ld,a]
  split <;> simp [div_eq_mul_inv]

lemma log_eval (ax : Coordinates (Sum.elim z x) D)
    (nf : ∀ i t,f i t≠0) (h : Along D x f g) (c : I → J) :
    vol g c=SigmaVolumeModel.logdet D (join z f c)*((∏ j,z j)*(∏ i,x i)) := by
  have u : (∏ j,z j)≠0 := prod_ne_zero_iff.mpr fun j _ => ax.ai.ne_zero (.inl j)
  have v : (∏ j,x j)≠0 := prod_ne_zero_iff.mpr fun j _ => ax.ai.ne_zero (.inr j)
  have w : (∏ j,f j (c j))≠0 := prod_ne_zero_iff.mpr fun j _ => nf j _
  unfold SigmaVolumeModel.logdet
  rw [ordinary_eval ax nf h,prod_mul_distrib,prod_div_distrib]
  simp only [join,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,vol]
  rw [mul_div_mul_right _ _ w]
  field_simp

theorem bound [Finite J] [Nonempty J] (l : Tendsto H u atTop)
    (ax : Coordinates (Sum.elim z x) D)
    (q : ∀ j,Sum.elim z x j ∈ small l)
    (mf : ∀ i t,f i t∈Hull (Sum.elim z x)) (nf : ∀ i t,f i t≠0)
    (ng : ∀ i t,g i t≠0) (h : Along D x f g) :
    Budget u H (join z f) (vol g) := by
  have fn (c : I → J) (j) : join z f c j≠0 := by
    rcases j with j|i
    · exact ax.ai.ne_zero (.inl j)
    exact nf i _
  have fm (c : I → J) (j) : join z f c j∈Hull (Sum.elim z x) := by
    rcases j with j|i
    · exact axis (Sum.elim z x) (.inl j)
    exact mf i _
  have d (c : I → J) : SigmaVolumeModel.logdet D (join z f c) ≠ 0 :=
    left_ne_zero_of_mul (by rw [←log_eval ax nf h]; exact prod_ne_zero_iff.mpr fun i _ => ng i _)
  have u : (∏ j,z j)≠0 := prod_ne_zero_iff.mpr fun j _ => ax.ai.ne_zero (.inl j)
  have v : (∏ j,x j)≠0 := prod_ne_zero_iff.mpr fun j _ => ax.ai.ne_zero (.inr j)
  exact SigmaTri.normalize (ax.budget l q fm (fun c => logged.mp (d c))) fn d
    (mul_ne_zero u v) (log_eval ax nf h)

#print axioms ordinary_eval
#print axioms log_eval
#print axioms bound
end
end SigmaIncline
