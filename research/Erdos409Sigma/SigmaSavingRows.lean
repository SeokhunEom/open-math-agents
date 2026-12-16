import SigmaSavingLift

/-! Read off one initial state and all input primes from each row and reorder them in the common coordinates. -/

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
open SigmaUltralog (N Z N_add N_mul)
open SigmaRank (nextVal Run)
variable {u : Ultrafilter ℕ} {A I R : Type} {m : ℕ}
variable {lvl : ℕ → ℕ} {s : ℕ → A → ℕ} {q a : ℕ → I → ℕ → ℕ}

abbrev Steps (I : Type) (m : ℕ) := I ×ₗ Fin m
abbrev atStep (i : I) (r : Fin m) : Steps I m := toLex (i,r)
abbrev initial (q a : ℕ → ℕ) : ℕ := a 0*(q 0)^2

def entries (m : ℕ) (q a : ℕ → ℕ) : Option (Fin m) → ℕ
  | none => initial q a
  | some j => q j

abbrev starts (q a : ℕ → I → ℕ → ℕ) (n : ℕ) (i : I) := initial (q n i) (a n i)
abbrev first (q : ℕ → I → ℕ → ℕ) (n : ℕ) (i : I) := q n i 0
abbrev input (m : ℕ) (q : ℕ → I → ℕ → ℕ) (n : ℕ) (j : Steps I m) :=
  q n (ofLex j).1 (ofLex j).2
abbrev output (m : ℕ) (q : ℕ → I → ℕ → ℕ) (n : ℕ) (j : Steps I m) :=
  q n (ofLex j).1 ((ofLex j).2.val+1)

def address (m : ℕ) : Axis A I (Steps I m) → (I × Option (Fin m)) ⊕ A :=
  Sum.elim Sum.inr (Sum.elim (fun i => .inl (i,none))
    (fun j => .inl ((ofLex j).1,some (ofLex j).2)))

lemma address_injective (m : ℕ) : Function.Injective (address (A:=A) (I:=I) m) := by
  let f : (I × Option (Fin m)) ⊕ A → Axis A I (Steps I m) :=
    Sum.elim (fun i => .inr (i.2.elim (.inl i.1) (fun j => .inr (atStep i.1 j)))) Sum.inl
  have l : Function.LeftInverse f (address m) := by
    rintro (i|i|i) <;> rfl
  exact l.injective

lemma row_independent (v : AlgebraicIndependent ℚ (Z u (fun n =>
    Sum.elim (fun p : I × Option (Fin m) => entries m (q n p.1) (a n p.1) p.2) (s n)))) :
    AlgebraicIndependent ℚ (roots u s (starts q a) (input m q)) := by
  convert! v.comp (address m) (address_injective m) using 1
  funext j
  rcases j with i|i|i <;> rfl

#print axioms row_independent
end
end SigmaSaving
