import SigmaGaleLength

/-! Differentiate over the table field with the broad argument as a local parameter. -/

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
open SigmaExcess (excess earn earn_mean)
variable {M : ℕ → ℕ}

structure Axis (l : Tendsto V u atTop) (a : ℕ → ℕ) (P : Derivation ℚ (U u) (U u)) : Prop where
  seed : Seed l a
  fix : ∀ t∈constantField l,P t=0
  unit : P (N u a)=1

theorem axis_exists (s : Seed l a) : ∃ P,Axis l a P := by
  have i : AlgebraicIndependent (constants l) (fun _ : Unit => N u a) :=
    algebraicIndependent_unique_type_iff.mpr s.transcendental
  obtain ⟨D,w⟩ := derivation_of_independent i (fun _ => (1:U u))
  exact ⟨SigmaDouble.rationalDer (l:=l) D,s,fun t h => D.map_algebraMap ⟨t,h⟩,w ()⟩

lemma Axis.closed (h : Axis l a P) (y : Y∈base l a) : P Y∈base l a := by
  apply SigmaSharp.preserve (le_acl _) _ y (mem_acl.mp y)
  intro t ht
  have z : (constantField l).adjoinSet {variableAt u a}=
      adjoin ℚ ((constantField l:Set (U u))∪{variableAt u a}) := by
    rw [adjoinSet,restrictScalars_adjoin]
  rw [z] at ht
  apply SigmaSharp.adjoin_values (z ▸ le_acl ((constantField l).adjoinSet {variableAt u a})) _ ht
  rintro w (k|rfl)
  · rw [h.fix w k];exact zero_mem _
  change P (N u a)∈_
  rw [h.unit];exact one_mem _

lemma Axis.constant (h : Axis l a P) (y : Y∈base l a) (e : P Y=0) : Y∈constants l := by
  by_contra v
  have g : Y∉(constantField l).acl := fun t => v (SigmaTables.algebraic (mem_acl.mp t))
  have m : N u a∈SigmaQuota.line (constantField l) Y := by
    rw [SigmaQuota.exchange y g]
    exact SigmaQuota.enters _ _
  exact one_ne_zero (h.unit.symm.trans (SigmaQuota.fixed_line h.fix e m))

#print axioms Axis
#print axioms axis_exists
#print axioms Axis.closed
#print axioms Axis.constant
end
end SigmaGale
