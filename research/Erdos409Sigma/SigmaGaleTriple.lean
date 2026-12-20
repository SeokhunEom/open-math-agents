import SigmaGaleCapture
import SigmaGaleRepresent

/-! Exclusion of the remaining independent triple over a broad seed. -/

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

lemma unlisted (g : Triples u 8 V q b r y z₀) (v : N u q∉base l a) :
    ¬Small u V plain q := by
  intro j
  have e : SigmaTables.listed u V q := by
    refine ⟨j,6,?_⟩
    filter_upwards [g] with i w
    have m := w.cell
    exact (SigmaDune.below (show 1< V i by have := m.level;omega) ((Nat.le_mul_of_pos_left _ m.ap).trans
      ((Nat.le_mul_of_pos_left _ m.cp).trans m.cap))).le
  exact v (SigmaQuota.lower (constantField l) (variableAt u a) (SigmaTableFactor.constant l e))

theorem triple (s : Seed l a) (g : Triples u 8 V q b r y z₀)
    (v : Outside (base l a) b q r) (p : N u b*(N u q*N u r)^2∈base l a) : False := by
  obtain ⟨P,h⟩ := axis_exists s
  have e : N u b*(N u q*N u r)^2∈regular l := mul_mem (SigmaDenominators.nat_mem l b)
    (pow_mem (mul_mem (SigmaDenominators.nat_mem l q) (SigmaDenominators.nat_mem l r)) 2)
  obtain ⟨f,k⟩ := represent s p e
  exact v.1 (h.capture (g.mono fun _ t => t.px) (g.mono fun _ t => t.pq)
    (g.mono fun _ t => t.qx.symm) (unlisted g v.2.1)
    (unlisted g.swap fun w => v.2.2 (SigmaQuota.lower _ _ w))
    (g.mono fun _ t => t.low.le) (g.mono fun _ t => t.lowq.le)
    (g.mono fun _ t => t.pa) f k)

#print axioms unlisted
#print axioms triple
end
end SigmaGale
