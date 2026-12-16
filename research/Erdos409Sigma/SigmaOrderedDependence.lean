import SigmaOrderedValues

/-! Pass from the rank estimate to a rational polynomial on the combined observations, allowing different choices at every level. -/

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
variable {I : Type} {D₀ h m : ℕ} {u : Ultrafilter ℕ} {M B : ℕ → ℕ} {q a : ℕ → I → ℕ → ℕ}
variable [Fintype I] [LinearOrder I] {W : Set (Index Unit I (SigmaSaving.Steps I m))}
open MvPolynomial

def readings (D₀ m h M B : ℕ) : Set (Fin (D₀+1) → ℚ) :=
  {x | ∃ q a,Short D₀ h m M B q a ∧ ∃ t : Tags D₀ m,x = observe q a t}

def liftRows {T : Type} (u : Ultrafilter ℕ) (x : ℕ → T → ℚ) (i : T) :=
  liftQ u (fun n => x n i)

theorem dependence [Nonempty I] (p : 0 < h) (c : 7*h ≤ Fintype.card I)
    (l : Tendsto M u atTop) (x : ℕ → I × Fin (D₀+1) → ℚ)
    (e : ∀ n i,(fun j => x n (i,j)) ∈ readings D₀ m h (M n) (B n)) :
    ¬ AlgebraicIndependent ℚ (liftRows u x) := by
  intro v
  choose q a f t r using e
  let W := keep (read (anchorField (N u B)) (Z u (starts q a)) (Z u (input m q)))
  let z (n i) := starts q a n i - B n
  have w : ∀ n, Window D₀ h (M n) (B n) (starts q a n) (first q n) (z n) (input m q n)
      (input m a n) (output m q n) (output m a n) := fun n => as_window (f n)
  have g := rank (W:=W) p c l w (SigmaSaving.row_flow u (fun n i => (f n i).run)) rfl
  have b : ∀ j,liftRows u x j ∈ Hull (chosen u B (starts q a) (input m q) W) := by
    rintro ⟨i,j⟩
    have a' : liftRows u x (i,j) =
        liftQ u (fun n => observe (q n i) (a n i) (t n i) j) :=
      congrArg (liftQ u) (funext fun n => congrFun (r n i) j)
    rw [a']
    exact reading (B:=B) (W:=W) (q:=q) (a:=a) (fun n i => (f n i).run) rfl i (fun n => t n i) j
  have k := compare v b
  rw [Fintype.card_prod,Fintype.card_fin,mul_comm] at k
  exact g.not_ge k

#print axioms dependence
end
end SigmaOrdered
