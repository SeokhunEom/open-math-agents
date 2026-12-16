import SigmaDoubleAlgebraic

/-! Dual coordinates for independent pairs over shared parameters. -/

namespace SigmaDouble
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
variable {A I F E : Type} [Field F] [CharZero F] [Field E] [CharZero E]
variable {s : A → F} {d : Columns A I → Derivation ℚ F F} {a q : I → F}
variable {T : Set E} {P Q : Derivation ℚ E E} {X Y Z R : E}
variable {i j : I} {k : Fin 2} {φ : E →+* F}

lemma initial_a (s : A → F) (a q : I → F) (i) : a i∈Hull (vars s a q) :=
  axis (vars s a q) (.inr (i,0))

lemma initial_q (s : A → F) (a q : I → F) (i) : q i∈Hull (vars s a q) :=
  axis (vars s a q) (.inr (i,1))

lemma inside (s : A → F) (a q : I → F) : Hull s ≤ Hull (vars s a q) :=
  hull_le fun i => axis (vars s a q) (.inl i)

variable (c : Coordinates (vars s a q) d)
include c

lemma along_a (i j : I) (k) : along d i k (a j)=if i=j ∧ k=0 then 1 else 0 := by
  simpa only [vars,Sum.elim_inr,Matrix.cons_val_zero,Sum.inr.injEq,Prod.mk.injEq] using
    c.dual (.inr (i,k)) (.inr (j,0))

lemma along_q (i j : I) (k) : along d i k (q j)=if i=j ∧ k=1 then 1 else 0 := by
  simpa only [vars,Sum.elim_inr,Matrix.cons_val_one,Matrix.cons_val_zero,Sum.inr.injEq,Prod.mk.injEq] using
    c.dual (.inr (i,k)) (.inr (j,1))

lemma along_fixed (i : I) (k) {t : F} (h : t∈Hull s) : along d i k t=0 := by
  apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp h)
  rintro _ ⟨j,rfl⟩
  simpa only [vars,Sum.elim_inl,reduceCtorEq,↓reduceIte] using
    c.dual (.inr (i,k)) (.inl j)

#print axioms initial_a
#print axioms initial_q
#print axioms inside
#print axioms along_a
#print axioms along_q
#print axioms along_fixed
end
end SigmaDouble
