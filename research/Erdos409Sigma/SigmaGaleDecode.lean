import SigmaGaleProcess

/-! An element algebraic over a single natural parameter is readable with that parameter as label. -/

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
open SigmaOrbit (boundedHeight)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
variable {B₀ : ℕ → ℝ}
open Polynomial
variable {F : Type} [Field F] [CharZero F]
open SigmaPlace (place nat_place prime_nz table_mem fall_mem fall_table)
open SigmaSpin (Vanishes)
open SigmaTables (ringAt)
open SigmaPitch (due earnings)
open SigmaRank (unit_nat)
open ArithmeticJacobian
variable {q b r₀ : ℕ → ℕ} {D₀ : Derivation ℚ (U u) (U u)}
open SigmaReef (Triples)
open SigmaDune (Outside)
variable {y z₀ c₀ x t₀ : ℕ → ℕ}

lemma decode (h : X∈base l a) : X∈SigmaLookup.lookup l a := by
  let C := ((SigmaLookup.lookup l a).toSubfield).toIntermediateField
    (show ∀ z : ℚ,algebraMap ℚ (U u) z∈(SigmaLookup.lookup l a).toSubfield from
      fun z => SubfieldClass.ratCast_mem _ z)
  have b : (constantField l).adjoinSet {variableAt u a}≤ C := by
    refine adjoinSet_le_iff.mpr ⟨fun _ e => SigmaTables.plain_le l a e,
      Set.singleton_subset_iff.mpr ?_⟩
    exact SigmaLookup.on_label l a (fun _ j => (j:ℚ))
  obtain ⟨f,n,e⟩ := mem_acl.mp h
  rw [aeval_def,←eval_map] at e
  exact SigmaTables.read_closed (l:=l) a _ (fun t => b t.2) f n e

lemma readable (h : N u x∈base l a) : Small u V a x := by
  have v : Small u V a (fun i => (x i:ℚ)) := SigmaLookup.read_mk.mp (decode h)
  simpa using v.map (fun t => t.num.natAbs)

#print axioms decode
#print axioms readable
end
end SigmaGale
