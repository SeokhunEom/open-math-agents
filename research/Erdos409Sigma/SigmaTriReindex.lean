import SigmaTriLayout

/-! Separate starting values and ordered primes while preserving algebraic independence. -/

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

abbrev start (p : Fin m → ℕ → ℕ) (s : ℕ → A → ℕ) (r : ℕ → ℕ) (n : ℕ) :=
  Sum.elim (s n) (fun j => r (p j n))

def independent (v : Ultrafilter ℕ) (p : Fin m → ℕ → ℕ) (s : ℕ → A → ℕ) (f : ℕ → Slot → ℕ) :=
  AlgebraicIndependent ℚ (Z v (fun n => Sum.elim
    (fun i : Fin m × Slot => f (p i.1 n) i.2) (s n)))

lemma reindex (h : independent v p s (items r x)) :
    AlgebraicIndependent ℚ (Sum.elim (Z v (start p s r)) (Z v (array p x))) := by
  unfold independent at h
  convert! h.comp place place_inj using 1
  funext j
  rcases j with (j|j)|j <;> rfl

lemma on_earlier {j : Rows m} {l : Step} (h : l < (ofLex j).2) :
    toLex ((ofLex j).1,l) < j := by
  obtain ⟨⟨c,k⟩,rfl⟩ := toLex.surjective j
  exact Prod.Lex.right _ h

#print axioms reindex
#print axioms on_earlier
end
end SigmaTri
