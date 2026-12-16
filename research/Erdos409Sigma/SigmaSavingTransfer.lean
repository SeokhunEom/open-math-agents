import SigmaSavingChronological

/-! Identify the two families of coordinates and all their logarithmic factors in the ultraproduct. -/

namespace SigmaSaving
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
open SigmaUltralog (Z N)
variable {A I J : Type} {u : Ultrafilter ℕ}
variable {s : ℕ → A → ℕ} {X r z : ℕ → I → ℕ} {q a y b : ℕ → J → ℕ}
variable {Q lvl : ℕ → ℕ} {H : ℕ → ℝ}

abbrev family (s : ℕ → A → ℕ) (X z : ℕ → I → ℕ) (q a : ℕ → J → ℕ) (n : ℕ) :=
  charts (rat (s n)) (rat (X n)) (rat (z n)) (rat (q n)) (rat (a n))

abbrev values (Q : ℕ → ℕ) (s : ℕ → A → ℕ) (X z : ℕ → I → ℕ) (q a : ℕ → J → ℕ) (n : ℕ) :=
  jac (Q n:ℚ) (rat (s n)) (rat (X n)) (rat (z n)) (rat (q n)) (rat (a n))

lemma lift_chart (t : Menu J) (i : Axis A I J) :
    charts (Z u s) (Z u X) (Z u z) (Z u q) (Z u a) t i =
      liftQ u (fun n => family s X z q a n t i) := by
  rcases t with _|c
  · rcases i with i|i|j <;> rfl
  rcases i with i|i|j
  · rfl
  · rfl
  exact SigmaRank.transport_point (φ:=RingHom.id (U u))
    (s:=fun n => rat (q n) j) (t:=fun n => rat (a n) j)
    (x:=Z u q j) (a:=Z u a j) rfl rfl (c j)

lemma lift_jac (t : Menu J) (i : Axis A I J) :
    jac (N u Q) (Z u s) (Z u X) (Z u z) (Z u q) (Z u a) t i =
      liftQ u (fun n => values Q s X z q a n t i) := by
  have f (j c) : SigmaRank.factor (Z u q j) (Z u a j) c =
      liftQ u (fun n => SigmaRank.factor (rat (q n) j) (rat (a n) j) c) :=
    SigmaRank.transport_factor (φ:=RingHom.id (U u))
      (s:=fun n => rat (q n) j) (t:=fun n => rat (a n) j)
      (x:=Z u q j) (a:=Z u a j) rfl rfl c
  rcases t with _|c <;> rcases i with i|i|j <;>
    simp only [values,jac,join,Sum.elim_inl,Sum.elim_inr,f] <;>
    simp only [N,Z,rat,liftQ,←map_one (Ultrafield.mk (u:=u) (F:=fun _ => ℚ)),
      ←map_mul,←mk_div] <;> rfl

lemma lift_product [Fintype A] [Fintype I] [Fintype J] (t : Menu J) :
    (∏ i,jac (N u Q) (Z u s) (Z u X) (Z u z) (Z u q) (Z u a) t i) =
      liftQ u (fun n => ∏ i, values Q s X z q a n t i) := by
  have e : (fun n => ∏ i, values Q s X z q a n t i) =
      ∏ i, (fun n => values Q s X z q a n t i) := by ext; rw [prod_apply]
  rw [e,map_prod]
  exact prod_congr rfl fun i _ => lift_jac t i

#print axioms lift_chart
#print axioms lift_jac
#print axioms lift_product
end
end SigmaSaving
