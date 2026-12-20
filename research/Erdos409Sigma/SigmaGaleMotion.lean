import SigmaGaleBill

/-! A common parameter field and a varying coordinate determine every derivative of an algebraic function. -/

namespace SigmaGale
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}

structure Model (T : Set (U u)) (X : U u) (P : Derivation ℚ (U u) (U u))
    (φ : I → U u →+* U v) (z : A → U v) (x : I → U v)
    (D : A ⊕ I → Derivation ℚ (U v) (U v)) : Prop where
  coord : Coordinates (Sum.elim z x) D
  values : ∀ j,φ j X=x j
  shared : ∀ j,∀ t∈T,φ j t∈Hull z
  fixed : ∀ t∈T,P t=0
  unit : P X=1

lemma fixed (c : Coordinates (Sum.elim z x) D) (i : I) {t : U v}
    (h : t∈Hull z) : D (.inr i) t=0 := by
  apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp h)
  rintro _ ⟨j,rfl⟩
  simpa using c.dual (.inr i) (.inl j)

lemma inside (z : A → U v) (x : I → U v) : Hull z≤ Hull (Sum.elim z x) :=
  SigmaIntersection.hull_le fun i => axis (Sum.elim z x) (.inl i)

lemma Model.mem (h : Model T X P φ z x D) (y : Y∈closureOf (insert X T)) (i) :
    φ i Y∈Hull (Sum.elim z x) := by
  apply SigmaDouble.contains _ y
  rintro a (rfl|e)
  · rw [h.values]
    exact axis (Sum.elim z x) (.inr i)
  exact inside z x (h.shared i _ e)

#print axioms Model
#print axioms fixed
#print axioms inside
#print axioms Model.mem
end
end SigmaGale
