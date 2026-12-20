import SigmaBridgeMargin

/-! Collect paths lying in a common affine congruence class. -/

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
variable {M Q B : ℕ} {c : Fin 2 → ℕ}

def affine (B : ℕ) (c : Fin 2 → ℕ) (p : Path) :=
  B+p.x+∑ j, c j*entry p (some j)

abbrev shift (Q B : ℕ) (c : Fin 2 → ℕ) (p : Path) := affine B c p / Q

structure Pack (M Q B : ℕ) (c : Fin 2 → ℕ) (x : I → Path) : Prop where
  pos : 0< Q
  le : Q≤ M
  big : M^4≤ Q^5
  intercept : B< Q
  coef : ∀ i,c i< Q
  row : ∀ i,Fit M (x i)
  div : ∀ i,Q ∣ affine B c (x i)

variable {x : I → Path} (p : Pack M Q B c x)
include p

lemma Pack.bounds (j : Params 2) : 0 < params Q B c j ∧ params Q B c j ≤ M := by
  rcases j with _|_|i
  · exact ⟨p.pos,p.le⟩
  · exact ⟨Nat.succ_pos _,p.intercept.trans_le p.le⟩
  exact ⟨Nat.succ_pos _,(p.coef i).trans_le p.le⟩

lemma Pack.eq (i) : Q*shift Q B c (x i)=affine B c (x i) :=
  Nat.mul_div_cancel' (p.div i)

lemma Pack.positive (i) : 0< shift Q B c (x i) := by
  have e := p.eq i
  have m := (p.row i).first
  apply Nat.pos_of_ne_zero
  intro u
  rw [u,mul_zero,affine] at e
  omega

lemma Pack.restrict (f : A → I) : Pack M Q B c (x ∘ f) :=
  ⟨p.pos,p.le,p.big,p.intercept,p.coef,fun i => p.row (f i),fun i => p.div (f i)⟩

#print axioms Pack.bounds
#print axioms Pack.eq
#print axioms Pack.positive
#print axioms Pack.restrict
end
end SigmaBridge
