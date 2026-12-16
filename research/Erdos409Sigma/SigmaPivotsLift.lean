import SigmaPivotsJac

/-! The replacement charts and logarithmic determinant products pass to the ultrafield. -/

namespace SigmaPivots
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
open ArithmeticJacobian
open SigmaSaving (rat)
open SigmaUltralog (N Z)
variable {A I : Type} {u : Ultrafilter ℕ}
variable {s : ℕ → A → ℕ} {x y b t : ℕ → I → ℕ}
variable {H : ℕ → ℝ}

abbrev atN (s : ℕ → A → ℕ) (x y : ℕ → I → ℕ) (n : ℕ) :=
  chart (rat (s n)) (rat (x n)) (rat (y n))

abbrev jacN (s : ℕ → A → ℕ) (x y b t : ℕ → I → ℕ) (n : ℕ) :=
  jac (rat (s n)) (rat (x n)) (rat (y n)) (rat (b n)) (rat (t n))

lemma lift (f : I → Bool) (i : A ⊕ I) :
    chart (Z u s) (Z u x) (Z u y) f i = liftQ u (fun n => atN s x y n f i) := by
  cases i with
  | inl i => rfl
  | inr i =>
    cases e : f i <;> simp only [atN,chart,Sum.elim_inr,switch,e,Bool.false_eq_true,↓reduceIte] <;> rfl

lemma lift_jac (f : I → Bool) (i : A ⊕ I) :
    jac (Z u s) (Z u x) (Z u y) (Z u b) (Z u t) f i =
      liftQ u (fun n => jacN s x y b t n f i) := by
  rcases i with i|j
  · simp only [jacN,jac,Sum.elim_inl,Z,N,rat,liftQ,
      ←map_one (Ultrafield.mk (u:=u) (F:=fun _ => ℚ)),←mk_div]
    rfl
  cases e : f j <;> simp only [jacN,jac,Sum.elim_inr,weight,e,Bool.false_eq_true,↓reduceIte,
    Z,N,rat,liftQ,←map_one (Ultrafield.mk (u:=u) (F:=fun _ => ℚ)),←mk_div] <;> rfl

lemma lift_product [Fintype A] [Fintype I] (f : I → Bool) :
    (∏ i,jac (Z u s) (Z u x) (Z u y) (Z u b) (Z u t) f i) =
      liftQ u (fun n => ∏ i,jacN s x y b t n f i) := by
  have e : (fun n => ∏ i,jacN s x y b t n f i) = ∏ i,(fun n => jacN s x y b t n f i) := by
    ext
    rw [prod_apply]
  rw [e,map_prod]
  exact prod_congr rfl fun i _ => lift_jac f i

#print axioms lift
#print axioms lift_jac
#print axioms lift_product
end
end SigmaPivots
