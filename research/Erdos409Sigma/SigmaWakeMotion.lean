import SigmaWakeTransition

/-! The logarithmic velocity of the complementary coordinate is the negative exponent. -/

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
variable (g : Transition u M w k P q a y b)
include g

lemma Transition.qnz : N u q≠0 :=
  mk_ne_zero.mpr (g.cop.mono fun _ t => Nat.cast_ne_zero.mpr t.1.ne')

lemma Transition.anz : N u a≠0 :=
  mk_ne_zero.mpr (g.cop.mono fun _ t => Nat.cast_ne_zero.mpr t.2.1.ne')

lemma Transition.fixed (t : N u a*N u q^k∈E.acl) (f : ∀ v∈E,D v=0) :
    N u a∈line E (N u q) ∧ D (N u a*N u q^k)=0 := by
  have v := (line E (N u q)).div_mem ((acl_mono (le_adjoinSet E {N u q})) t)
    (pow_mem (enters E _) k)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ g.qnz)] at v
  exact ⟨v,deriv_zero_of_isAlgebraic (SigmaPitch.based D f) (mem_acl.mp t)⟩

lemma Transition.motion (e : D (N u a*N u q^k)=0) (z : D (N u q)=N u q) :
    D (N u a)=-(k:U u)*N u a := by
  have h := ld_pow D g.qnz k
  rw [ld,ld,z,div_self g.qnz,mul_one] at h
  have w := (div_eq_iff (pow_ne_zero k g.qnz)).mp h
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,w] at e
  apply mul_right_cancel₀ (pow_ne_zero k g.qnz)
  linear_combination e

lemma Transition.out (a₀ : N u a∈H) (q₀ : N u q∈H) : N u b*N u y^2∈H := by
  let t : H := ⟨N u q,q₀⟩
  have m : aeval (N u q) P∈H := by
    rw [show N u q=H.val t from rfl,aeval_algHom_apply]
    exact (aeval t P).property
  rw [←g.eq]
  exact sub_mem (mul_mem (add_mem a₀ (one_mem _)) m) (one_mem _)

#print axioms Transition.qnz
#print axioms Transition.anz
#print axioms Transition.fixed
#print axioms Transition.motion
#print axioms Transition.out
end
end SigmaWake
