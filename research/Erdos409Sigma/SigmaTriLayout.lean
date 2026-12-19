import SigmaTriContradiction
import SigmaCopiesAll

/-! Order each copy by time, with all starting values to the left of the ordered prime variables. -/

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

abbrev Step := Fin 6
abbrev Slot := Option Step
abbrev Rows (m : ℕ) := Fin m ×ₗ Step

def place : (H ⊕ Fin m) ⊕ Rows m → (Fin m × Slot) ⊕ H :=
  Sum.elim (Sum.elim Sum.inr (fun i => .inl (i,none)))
    (fun j => .inl ((ofLex j).1,some (ofLex j).2))

lemma place_inj : Function.Injective (place (H:=H) (m:=m)) := by
  rintro ((j|i)|i) ((k|l)|l) g <;> simp only [place,Sum.elim_inl,Sum.elim_inr,
    Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,Prod.mk.injEq,Option.some.injEq] at g ⊢
  · exact g
  · exact g.1
  · exact g.2
  · exact g.2
  exact ofLex.injective (Prod.ext g.1 g.2)

lemma rows_count (m) : Fintype.card (Rows m) = m*6 := by
  rw [Fintype.card_congr (ofLex : Rows m ≃ Fin m × Step),Fintype.card_prod,Fintype.card_fin]
  simp [Step]

def array (p : Fin m → ℕ → ℕ) (x : ℕ → Step → ℕ) (n : ℕ) (i : Rows m) :=
  x (p (ofLex i).1 n) (ofLex i).2

def items (r : ℕ → ℕ) (x : ℕ → Step → ℕ) (n : ℕ) : Slot → ℕ
  | none => r n
  | some j => x n j

#print axioms place_inj
#print axioms rows_count
end
end SigmaTri
