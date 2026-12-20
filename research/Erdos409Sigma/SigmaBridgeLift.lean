import SigmaBridgeCharts

/-! Lift the two sets of local choices without changing their evaluations. -/

namespace SigmaBridge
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
open SigmaSaving (Axis join rat multipliers balance shared large_unit swap_root profit columns
  root_dual prime_dual front blocks slopes_det diag roots)
open SigmaTall (Chart point factor Cell)
open SigmaUltralog (Z N)
variable {A I : Type} {u : Ultrafilter ℕ}
variable {s : ℕ → A → ℕ} {X g z q a y b : ℕ → I → ℕ}
variable {Q lvl : ℕ → ℕ} {H : ℕ → ℝ}

abbrev family (s : ℕ → A → ℕ) (X z : ℕ → I → ℕ) (q a : ℕ → I → ℕ) (n : ℕ) :=
  charts (rat (s n)) (rat (X n)) (rat (z n)) (rat (q n)) (rat (a n))

abbrev values (Q : ℕ → ℕ) (s : ℕ → A → ℕ) (X g z : ℕ → I → ℕ) (q a : ℕ → I → ℕ) (n : ℕ) :=
  jac (Q n:ℚ) (rat (s n)) (rat (X n)) (rat (g n)) (rat (z n)) (rat (q n)) (rat (a n))

lemma lift_chart (t : Menu I) (i : Axis A I I) :
    charts (Z u s) (Z u X) (Z u z) (Z u q) (Z u a) t i =
      liftQ u (fun n => family s X z q a n t i) := by
  rcases t with _|c
  · rcases i with i|i|j <;> rfl
  rcases i with i|i|j
  · rfl
  · simp only [family,charts,SigmaSaving.join,Sum.elim_inl,Sum.elim_inr,pick,Z,N,rat,liftQ]
    split
    · simp only [←map_pow,←map_mul]
      rfl
    rfl
  exact SigmaTall.transport_point (φ:=RingHom.id (U u))
    (s:=fun n => rat (q n) j) (t:=fun n => rat (a n) j)
    (x:=Z u q j) (a:=Z u a j) rfl rfl (c.2 j)

lemma lift_jac (t : Menu I) (i : Axis A I I) :
    jac (N u Q) (Z u s) (Z u X) (Z u g) (Z u z) (Z u q) (Z u a) t i =
      liftQ u (fun n => values Q s X g z q a n t i) := by
  have f (j : I) (c : Chart width) : SigmaTall.factor (Z u q j) (Z u a j) c =
      liftQ u (fun n => SigmaTall.factor (rat (q n) j) (rat (a n) j) c) :=
    SigmaTall.transport_factor (φ:=RingHom.id (U u))
      (s:=fun n => rat (q n) j) (t:=fun n => rat (a n) j)
      (x:=Z u q j) (a:=Z u a j) rfl rfl c
  rcases t with _|c <;> rcases i with i|i|j <;>
    simp only [values,jac,SigmaSaving.join,Sum.elim_inl,Sum.elim_inr,f,cost] <;>
    (try split) <;>
    simp only [N,Z,rat,liftQ,←map_one (Ultrafield.mk (u:=u) (F:=fun _ => ℚ)),
      ←map_mul,←map_pow,←mk_div] <;> rfl

lemma lift_product [Fintype A] [Fintype I] (t : Menu I) :
    (∏ i,jac (N u Q) (Z u s) (Z u X) (Z u g) (Z u z) (Z u q) (Z u a) t i) =
      liftQ u (fun n => ∏ i, values Q s X g z q a n t i) := by
  have e : (fun n => ∏ i, values Q s X g z q a n t i) =
      ∏ i, (fun n => values Q s X g z q a n t i) := by ext; rw [prod_apply]
  rw [e,map_prod]
  exact prod_congr rfl fun i _ => lift_jac t i

#print axioms lift_chart
#print axioms lift_jac
#print axioms lift_product
end
end SigmaBridge
