import SigmaBridgeExpense

/-! Move the fourth-power bases into the front block without losing independence. -/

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
open SigmaSaving (Params params data shift_back lift_affine)
open SigmaUltralog (N_add N_mul N_ne)
variable {A I : Type} {u : Ultrafilter ℕ}
variable {x : ℕ → I → Path} {s : ℕ → A → ℕ}
variable {lvl Q B : ℕ → ℕ} {c : ℕ → Fin 2 → ℕ}

def address : Axis (A ⊕ I) I I → (I × Option (Fin 2)) ⊕ A
  | .inl (.inl a) => .inr a
  | .inl (.inr i) => .inl (i,some 0)
  | .inr (.inl i) => .inl (i,none)
  | .inr (.inr i) => .inl (i,some 1)

lemma addr : Function.Injective (address (A:=A) (I:=I)) := by
  rintro ((i|i)|i|i) ((j|j)|j|j) <;> simp [address]

abbrev fixed (s : ℕ → A → ℕ) (x : ℕ → I → Path) := fun n => anchor (s n) (x n)
abbrev col (x : ℕ → I → Path) (f : Path → ℕ) := fun n => f ∘ x n
abbrev axisSet (u : Ultrafilter ℕ) (s : ℕ → A → ℕ) (x : ℕ → I → Path) :=
  roots u (fixed s x) (col x Path.x) (col x Path.q)

lemma independent (v : AlgebraicIndependent ℚ (Z u (fun n =>
    Sum.elim (fun p : I × Option (Fin 2) => entry (x n p.1) p.2) (s n)))) :
    AlgebraicIndependent ℚ (axisSet u s x) := by
  convert! v.comp address addr using 1
  funext j
  rcases j with (i|i)|i|i <;> rfl

lemma inc : Hull (Z u s) ≤ Hull (Z u (fixed s x)) := by
  apply acl_mono
  apply IntermediateField.adjoin.mono
  rintro _ ⟨i,rfl⟩
  exact ⟨.inl i,rfl⟩

#print axioms addr
#print axioms independent
#print axioms inc
end
end SigmaBridge
