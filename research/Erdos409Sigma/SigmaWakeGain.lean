import SigmaWakeReduction
import SigmaWakeMotion

/-! At the output prime either the output itself or a unit detects the pole. -/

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

lemma Transition.gain (l : Tendsto M u atTop) (a₀ : N u a∈H) (q₀ : N u q∈H)
    (f : D (N u a*N u q^k)=0) (z : D (N u q)=N u q) :
    ∃ v∈H,v≠0 ∧ ld D v≠0 ∧ Pays u y v (ld D v) := by
  by_cases t : Vanishes u y (D (N u b*N u y^2))
  · obtain ⟨v,r,m,h⟩ := g.exceptional l a₀ q₀ f z (g.motion f z) t
    exact ⟨v,r,m.1,SigmaPitch.nonzero h,SigmaPitch.unit_price g.py m h⟩
  have e : N u b*N u y^2≠0 :=
    mul_ne_zero (mk_ne_zero.mpr (g.pos.mono fun _ r => Nat.cast_ne_zero.mpr r.ne'))
      (pow_ne_zero 2 (prime_nz g.py))
  have p : ld D (N u b*N u y^2)∉place u y := by
    intro r
    have v := SigmaSpin.vanish_mul (SigmaEcho.zero_at (b:=b) g.py rfl) r
    rw [ld,mul_div_cancel₀ _ e] at v
    exact t v
  exact ⟨_,g.out a₀ q₀,e,SigmaPitch.nonzero p,SigmaPitch.regular_price g.py g.pos t p⟩

#print axioms Transition.gain
end
end SigmaWake
