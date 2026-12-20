import SigmaAccordBudget

/-! The known quantity in both cases is the product of the chosen prime and its complement. -/

namespace SigmaAccord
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
open Finset
open SigmaTall (Step Slot Rows items array start independent reindex history
  Sample Samples Choice Accounts index exists_rows)
open SigmaTri (cl prior shared)
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
open SigmaCargo (included earlier constant transport)
variable {width w : ℕ}
variable {I H F : Type} [Field F] [CharZero F] {m : ℕ}
variable {u v : Ultrafilter ℕ} {p : Fin m → ℕ → ℕ} {r : ℕ → ℕ}
variable {A : Type} {s : ℕ → A → ℕ} {x a : ℕ → Step width → ℕ}

def triangular (T : Set F) (r : F) (x a : Step width → F) :=
  earlier T r x (fun i => a i*x i)

lemma transfer {T : Set (U u)} (g : ∀ j,Tendsto (p j) v u)
    (e : ∀ j,∀ t∈T,pull (g j) t ∈ Hull (Z v s))
    (t : triangular T (SigmaUltralog.N u r) (Z u x) (Z u a)) (j : Rows width m) :
    Z v (array p a) j*Z v (array p x) j∈
      cl (prior (Z v (start p s r)) (Z v (array p x)) j) := by
  let b := fun n i => a n i*x n i
  have l : earlier T (SigmaUltralog.N u r) (Z u x) (Z u b) := by
    intro i
    rw [Z,show (fun n => b n i)=(fun n => a n i*x n i) by rfl,N_mul]
    exact t i
  have z := transport g e l j
  rw [Z,show (fun n => array p b n j)=(fun n => array p a n j * array p x n j) by rfl,
    N_mul] at z
  exact z

lemma contained [LinearOrder I] {R : H → F} {X a : I → F}
    (z : ∀ i,a i*X i∈cl (prior R X i)) (n : ∀ i,X i≠0) (i) :
    a i∈Hull (Sum.elim R X) := by
  have p := included (a:=fun i => a i*X i) z i
  have s : X i∈Hull (Sum.elim R X) := axis (Sum.elim R X) (.inr i)
  rw [←mul_div_cancel_right₀ (a i) (n i)]
  exact (Hull (Sum.elim R X)).div_mem p s

#print axioms transfer
#print axioms contained
end
end SigmaAccord
