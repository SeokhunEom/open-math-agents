import SigmaGaleProcess
import SigmaWaveWindow

/-! Propagation through every fixed position of a boundary track with one broad seed. -/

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
open SigmaSail (Row Possible All Track Interior states)
variable {W₀ : ℕ → ℕ → ℕ} {p H K : ℕ → ℕ}

theorem forward (s : Seed l a) (v : ∀ᶠ i in u,Possible (V i) (x i) (b i))
    (h : N u x∈base l a) : All u (base l a) x ∧ N u b∈base l a := by
  unfold Possible at v
  choose! t q r y z g using fun i (e : ∃ t q r y z,Row (V i) (x i) (b i) t q r y z) => e
  have e : ∀ᶠ i in u,Row (V i) (x i) (b i) (t i) (q i) (r i) (y i) (z i) :=
    v.mono fun i k => g i k
  obtain ⟨u',v',w,m⟩ := process s e h
  exact ⟨Row.all e u' v' w,m⟩

theorem run (s : Seed l a) (g : Track u V W₀) (p : N u (W₀ 0)∈base l a) :
    ∀ j,All u (base l a) (W₀ j) := by
  have h (j : ℕ) : N u (W₀ j)∈base l a := by
    induction j with
    | zero => exact p
    | succ j ih => exact (forward s (g j) ih).2
  exact fun j => (forward s (g j) (h j)).1

#print axioms forward
#print axioms run
end
end SigmaGale
