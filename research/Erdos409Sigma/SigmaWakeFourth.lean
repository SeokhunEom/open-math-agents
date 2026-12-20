import SigmaWakeSpace

/-! The fourth-power shape is covered including an output involving two different squared primes. -/

namespace SigmaWake
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes mapped_scalar)
open SigmaPitch (Pays)
open Polynomial
variable {P : ℚ[X]} {R K : Type} [Field R] [CharZero R] [CommRing K] [Algebra ℚ K]
variable {σ : K →ₐ[ℚ] U u} {φ : K →ₐ[ℚ] R} {T A W : K}
variable {H : IntermediateField ℚ (U u)} {s : U u}

def quartic : ℚ[X] := X^4+X^3+X^2+X+1

lemma four : test 4 quartic≠0 := by
  apply passes (by decide)
  have h : quartic.natDegree=4 := by unfold quartic;compute_degree!
  rw [h]
  decide

lemma lift_four (h : ∀ᶠ i in u,b i*y i^2+1=(a i+1)*(q i^4+q i^3+q i^2+q i+1)) :
    (N u a+1)*aeval (N u q) quartic-1=N u b*N u y^2 := by
  simp only [quartic,map_add,map_pow,aeval_X,map_one]
  unfold N
  rw [sub_eq_iff_eq_add]
  simp only [←map_one (liftQ u),←map_mul,←map_add,←map_pow]
  apply mk_eq_mk.mpr
  filter_upwards [h] with i e
  simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply,Pi.one_apply]
  exact_mod_cast e.symm

#print axioms quartic
#print axioms four
#print axioms lift_four
end
end SigmaWake
