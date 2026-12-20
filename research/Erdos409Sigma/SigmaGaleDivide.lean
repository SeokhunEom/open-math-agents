import SigmaGaleRigidity

/-! Local divisibility at two distinct primes clears their product in the table ring. -/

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

lemma fall_two (p : ∀ᶠ i in u,(q i).Prime) (p' : ∀ᶠ i in u,(r i).Prime)
    (dis : ∀ᶠ i in u,q i≠r i) (n : X⁻¹∉place u q) (v : X⁻¹∉place u r)
    (w : X∈ringAt l) : X/(N u q*N u r)∈ringAt l := by
  have b : (X/N u q)⁻¹∉place u r := by
    intro z
    have t : (N u q)⁻¹∈place u r := SigmaPlace.nat_inverse
      (by filter_upwards [p,p',dis] with i f g h;exact (Nat.coprime_primes g f).mpr h.symm)
      (p.mono fun _ e => e.pos)
    have d := mul_mem z t
    rw [div_eq_mul_inv,mul_inv,inv_inv,mul_assoc,mul_inv_cancel₀ (show N u q≠0 from prime_nz p),mul_one] at d
    exact v d
  rw [←div_div]
  exact fall_table p' b (fall_table p n w)

#print axioms fall_two
end
end SigmaGale
