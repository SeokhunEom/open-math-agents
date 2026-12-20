import SigmaWakeFiber
import SigmaWakeInputs

/-! A polynomial transition with a fixed exponent. Neither of its coprime input factors needs to be prime. -/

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

structure Transition (u : Ultrafilter ℕ) (M : ℕ → ℕ) (w k : ℕ) (P : ℚ[X])
    (q a y b : ℕ → ℕ) : Prop where
  power : 0< k
  good : test k P≠0
  cop : ∀ᶠ i in u,0< q i ∧ 0< a i ∧ (q i).Coprime (a i)
  unit : ∀ᶠ i in u,(q i).Coprime k
  cap : ∀ᶠ i in u,M i≤ a i*q i^k ∧ a i*q i^k≤ M i^w
  py : ∀ᶠ i in u,(y i).Prime
  high : ∀ᶠ i in u,M i≤ y i
  pos : ∀ᶠ i in u,0< b i
  eq : (N u a+1)*aeval (N u q) P-1=N u b*N u y^2

lemma N_pow (u : Ultrafilter ℕ) (q : ℕ → ℕ) (k : ℕ) : N u (fun i => q i^k)=N u q^k := by
  unfold N
  rw [←map_pow]
  congr 1
  funext i
  exact Nat.cast_pow ..

variable (g : Transition u M w k P q a y b)
include g

lemma Transition.to_top (l : Tendsto M u atTop) : Tendsto y u atTop :=
  tendsto_atTop_mono' _ g.high l

lemma Transition.sizes (l : Tendsto M u atTop) :
    N u q∈small (rate_top l) ∧ N u a∈small (rate_top l) := by
  constructor
  · apply SigmaFerry.bounded l (w₀:=w)
    filter_upwards [g.cop,g.cap] with i r t
    exact ⟨r.1,(Nat.le_self_pow g.power.ne' _).trans ((Nat.le_mul_of_pos_left _ r.2.1).trans t.2)⟩
  apply SigmaFerry.bounded l (w₀:=w)
  filter_upwards [g.cop,g.cap] with i r t
  exact ⟨r.2.1,(Nat.le_mul_of_pos_right _ (pow_pos r.1 _)).trans t.2⟩

lemma Transition.height (l : Tendsto M u atTop) (f : inputs u q a) :
    (f:U u)∈small (rate_top (g.to_top l)) := by
  let d := g.to_top l
  have h : ∀ᶠ i in u,a i*q i^k≤ y i^w :=
    (g.high.and g.cap).mono fun _ v => v.2.2.trans (Nat.pow_le_pow_left v.1 _)
  have uq : N u q∈small (rate_top d) := by
    apply SigmaFerry.bounded d (w₀:=w)
    filter_upwards [g.cop,h] with i r t
    exact ⟨r.1,(Nat.le_self_pow g.power.ne' _).trans ((Nat.le_mul_of_pos_left _ r.2.1).trans
      t)⟩
  have ua : N u a∈small (rate_top d) := by
    apply SigmaFerry.bounded d (w₀:=w)
    filter_upwards [g.cop,h] with i r t
    exact ⟨r.2.1,(Nat.le_mul_of_pos_right _ (pow_pos r.1 _)).trans t⟩
  exact consists uq ua (fun c => SubfieldClass.ratCast_mem _ _) f

lemma Transition.large (l : Tendsto M u atTop) : Transcendental ℚ (N u a*N u q^k) := by
  rw [←N_pow,←N_mul]
  exact SigmaCopies.unbounded l (g.cap.mono fun _ e => e.1)

#print axioms Transition
#print axioms N_pow
#print axioms Transition.to_top
#print axioms Transition.sizes
#print axioms Transition.height
#print axioms Transition.large
end
end SigmaWake
