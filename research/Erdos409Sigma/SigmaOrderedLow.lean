import SigmaOrderedTight

/-! Give a rational polynomial dependence along any ultrafilter on runs with strictly bounded initial support. -/

namespace SigmaOrdered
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
open SigmaUltralog (Z N)
open SigmaRank (Run Tag Difference readAt)
open SigmaSaving (starts first initial input output atStep)
variable {I : Type} {D₀ h m M B : ℕ} {q a : ℕ → ℕ}
open MvPolynomial

def Low (D₀ h m M : ℕ) (q a : ℕ → ℕ) :=
  Run m M q a ∧ (a 0*q 0)^h*M ≤ M^(D₀*h)

lemma Low.tight (e : Low D₀ h m M q a) : Short D₀ h m M 1 q a := by
  have k := e.1.init.level
  refine ⟨e.1,one_pos,lt_of_lt_of_le (show 1 < M by omega) e.1.lo,?_⟩
  have t : initial q a - 1 ≤ q 0 * (a 0*q 0) :=
    (Nat.sub_le ..).trans_eq (by unfold initial;ring)
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left t h)).trans
  rw [mul_pow,mul_assoc,mul_pow (q 0) (M^D₀),←pow_mul]
  exact Nat.mul_le_mul_left _ e.2

theorem along {M : ℕ → ℕ} {u : Ultrafilter ℕ} (hp : 0 < h) (l : Tendsto M u atTop)
    (q a : ℕ → ℕ → ℕ) (e : ∀ n,Low D₀ h m (M n) (q n) (a n)) (t : ℕ → Tags D₀ m) :
    ∃ P : MvPolynomial (Fin (D₀+1)) ℚ,P ≠ 0 ∧
      ∀ᶠ n in u,eval (observe (q n) (a n) (t n)) P = 0 := by
  let q' (n : ℕ) (_ : Unit) := q n
  let a' (n : ℕ) (_ : Unit) := a n
  let W := keep (read (anchorField (N u (fun _ => 1))) (Z u (starts q' a')) (Z u (input m q')))
  let z (n : ℕ) (i : Unit) := starts q' a' n i - 1
  have p : ∀ n, Window D₀ h (M n) 1 (starts q' a' n) (first q' n) (z n) (input m q' n)
      (input m a' n) (output m q' n) (output m a' n) := fun n =>
    as_window (q:=q' n) (a:=a' n) (fun _ => (e n).tight)
  have r : ∀ n i,Run m (M n) (q' n i) (a' n i) := fun n _ => (e n).1
  have g := one_rank (W:=W) hp Fintype.card_unit.le l p (SigmaSaving.row_flow u r) rfl
  apply annihilator (x:=fun n => observe (q n) (a n) (t n))
  intro v
  have b := compare v (g:=chosen u (fun _ => 1) (starts q' a') (input m q') W)
    (fun j => reading (B:=fun _ => 1) (W:=W) r rfl () t j)
  rw [Fintype.card_fin] at b
  exact g.not_ge b

#print axioms Low.tight
#print axioms along
end
end SigmaOrdered
