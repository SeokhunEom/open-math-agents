import SigmaVolume3Combine

/-! Partial derivatives on each row over the shared field. -/

namespace SigmaVolume3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ} {a : ℕ → Fin 3 → ℕ}

variable {A I F : Type} [Field F] [CharZero F]
variable {s : A → F} {d : Columns A I → Derivation ℚ F F} {x : I → Fin 3 → F}

def vars (s : A → F) (x : I → Fin 3 → F) : Columns A I → F :=
  Sum.elim s (fun p => x p.1 p.2)

abbrev along (d : Columns A I → Derivation ℚ F F) (i : I) (j : Fin 3) :=
  d (.inr (i,j))

lemma initial (s : A → F) (x : I → Fin 3 → F) (i j) : x i j∈Hull (vars s x) :=
  axis (vars s x) (.inr (i,j))

lemma inside (s : A → F) (x : I → Fin 3 → F) : Hull s ≤ Hull (vars s x) :=
  hull_le fun i => axis (vars s x) (.inl i)

variable (e : Coordinates (vars s x) d)
include e

lemma along_x (i j : I) (k l) : along d i k (x j l)=if i=j ∧ k=l then 1 else 0 := by
  simpa only [vars,Sum.elim_inr,Sum.inr.injEq,Prod.mk.injEq] using
    e.dual (.inr (i,k)) (.inr (j,l))

lemma along_fixed (i : I) (k) {t : F} (h : t∈Hull s) : along d i k t=0 := by
  apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp h)
  rintro _ ⟨j,rfl⟩
  simpa only [vars,Sum.elim_inl,reduceCtorEq,↓reduceIte] using
    e.dual (.inr (i,k)) (.inl j)

#print axioms initial
#print axioms inside
#print axioms along_x
#print axioms along_fixed
end
end SigmaVolume3
