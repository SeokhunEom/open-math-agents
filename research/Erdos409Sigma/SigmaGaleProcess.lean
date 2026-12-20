import SigmaGaleTriple

/-! A known term over one broad seed recovers every input prime and the next term for every permitted boundary transition. -/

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

theorem process (s : Seed l a)
    (g : ∀ᶠ i in u,SigmaSail.Row (V i) (x i) (c₀ i) (b i) (q i) (r i) (y i) (z₀ i))
    (p : N u x∈base l a) :
    N u b∈base l a ∧ N u q∈base l a ∧ N u r∈base l a ∧ N u c₀∈base l a := by
  apply (s.row g p).resolve_right
  rintro ⟨_,h,k⟩
  rw [N_eq (g.mono fun _ e => e.input),N_mul,SigmaWake.N_pow,N_mul] at p
  exact triple s h k p

#print axioms process
end
end SigmaGale
