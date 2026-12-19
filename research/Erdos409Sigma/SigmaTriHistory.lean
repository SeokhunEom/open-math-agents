import SigmaTriReplace

/-! Every pulled state in the repeated tuple is algebraic over just its earlier axes. -/

namespace SigmaTri
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Finset SigmaRank
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → Step → ℕ}

lemma transfer {T : Set (U u)} (g : ∀ j,Tendsto (p j) v u)
    (e : ∀ j,∀ t∈T,pull (g j) t ∈ Hull (Z v s))
    (t : triangular T (SigmaUltralog.N u r) (Z u x) (Z u a)) (j : Rows m) :
    Z v (array p a) j * Z v (array p x) j^2 ∈
      cl (prior (Z v (start p s r)) (Z v (array p x)) j) := by
  obtain ⟨⟨k,i⟩,rfl⟩ := toLex.surjective j
  let B := prior (Z v (start p s r)) (Z v (array p x)) (toLex (k,i))
  have w : Hull (Z v s) ≤ cl B := by
    apply acl_mono
    apply adjoin.mono
    rintro _ ⟨b,rfl⟩
    exact .inl ⟨.inl b,rfl⟩
  have z := replace t (pull (g k)) i B (fun c h => w (e k _ h))
  have c : pull (g k) (SigmaUltralog.N u r) ∈ B := by
    rw [show SigmaUltralog.N u r=SigmaGenericPair.variableAt u r from rfl,pull_at]
    exact .inl ⟨.inr k,rfl⟩
  have d : ∀ l,l< i → pull (g k) (Z u x l)∈B := by
    intro l h
    rw [show Z u x l=SigmaGenericPair.variableAt u (fun n => x n l) from rfl,pull_at]
    exact .inr ⟨toLex (k,l),Prod.Lex.right _ h,rfl⟩
  specialize z c d
  change pull (g k) (SigmaGenericPair.variableAt u (fun n => a n i)) *
    pull (g k) (SigmaGenericPair.variableAt u (fun n => x n i))^2 ∈ cl B at z
  rw [pull_at,pull_at] at z
  exact z

#print axioms transfer
end
end SigmaTri
