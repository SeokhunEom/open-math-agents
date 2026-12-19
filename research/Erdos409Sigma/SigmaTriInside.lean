import SigmaTriTransfer
import SigmaFourthAxisAll

/-! Every tested rational function belongs to the same relative algebraic closure. -/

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
variable {u : Ultrafilter ℕ} {T : ℕ → ℝ}
open IntermediateField
variable {I H : Type} [Fintype I] [Fintype H]
variable {s : ℕ → H → ℕ} {x a y b : ℕ → I → ℕ} {M : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {V : ℕ → ℕ} {l : Tendsto V u atTop}

omit [Fintype H] [Fintype I] in
lemma inside {F : Type} [Field F] [CharZero F] {r : H → F} {z v : I → F}
    (h : ∀ i,v i∈Hull (Sum.elim r z)) (c : I → Chart) (j : H ⊕ I) :
    charts r z v c j∈Hull (Sum.elim r z) := by
  let E := Hull (Sum.elim r z)
  rcases j with j|i
  · exact axis (Sum.elim r z) (.inl j)
  have zz : z i∈E := axis (Sum.elim r z) (.inr i)
  have aa : v i∈E := h i
  exact SigmaFourthAxis.contains zz aa (c i)

#print axioms inside
end
end SigmaTri
