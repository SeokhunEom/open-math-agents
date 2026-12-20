import SigmaGaleRun

/-! An upper bound by a fixed power of the level yields the corresponding degree allowance. -/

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

lemma power_cap (l : Tendsto V u atTop) (m : ∀ᶠ i in u,0< x i)
    (e : ∀ᶠ i in u,x i≤ V i^k) : AtMost l k (N u x) := by
  apply SigmaOrbit.boundedHeight_mono (G:=rate x) _ (SigmaTables.actual_height l m)
  filter_upwards [m,e] with i p h
  have w := Real.log_le_log (show 0<(x i:ℝ) by exact_mod_cast p)
    (show (x i:ℝ)≤(V i:ℝ)^k by exact_mod_cast h)
  rw [Real.log_pow] at w
  exact w

lemma upper (v : ∀ᶠ i in u,Possible (V i) (x i) (b i))
    (e : ∀ᶠ i in u,q i∣x i) (l : Tendsto V u atTop) : AtMost l 8 (N u q) :=
  power_cap l ((v.and e).mono fun _ z => Nat.pos_of_dvd_of_pos z.2 (SigmaWave.positive z.1))
    ((v.and e).mono fun _ z => (Nat.le_of_dvd (SigmaWave.positive z.1) z.2).trans z.1.size)

#print axioms power_cap
#print axioms upper
end
end SigmaGale
