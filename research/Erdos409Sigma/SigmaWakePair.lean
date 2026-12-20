import SigmaHarborResult
import SigmaWakeCritical

/-! Lift a fixed zero and a transverse zero from algebraic residues, then match their orders. -/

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

lemma match_orders (p : ∀ᶠ i in u,(y i).Prime) (d : Tendsto y u atTop)
    (r : ∀ w,φ w=0 ↔ Vanishes u y (σ w))
    (m : ∀ w,σ w∈H) (h : ∀ w,σ w∈small (rate_top d))
    (v : IsAlgebraic ℚ (φ W)) (g : IsAlgebraic ℚ (φ T)) (e : φ T≠0)
    (a : Transcendental ℚ (σ W)) (f : D (σ W)=0) (j : D (σ T)=σ T) :
    ∃ z∈H,invertible u y z ∧ ld D z∉place u y := by
  let U₀ := minpoly ℚ (φ W)
  let V := minpoly ℚ (φ T)
  let Z := aeval W U₀
  let X₀ := aeval T V
  have vz : Vanishes u y (σ Z) :=
    (r _).mp (by rw [show Z=aeval W U₀ from rfl,←aeval_algHom_apply];exact minpoly.aeval ..)
  have vx : Vanishes u y (σ X₀) :=
    (r _).mp (by rw [show X₀=aeval T V from rfl,←aeval_algHom_apply];exact minpoly.aeval ..)
  have nz : σ Z≠0 := by
    rw [show Z=aeval W U₀ from rfl,←aeval_algHom_apply]
    exact fun k => a ⟨U₀,minpoly.ne_zero v.isIntegral,k⟩
  have dz : D (σ Z)=0 := by
    rw [show Z=aeval W U₀ from rfl,←aeval_algHom_apply,D.map_aeval,f,smul_zero]
  have dx : ¬Vanishes u y (D (σ X₀)) := by
    have b : (aeval (φ T)) (derivative V)≠0 :=
      (minpoly.irreducible g.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval ..)
    rw [show X₀=aeval T V from rfl,←aeval_algHom_apply,D.map_aeval,j,smul_eq_mul,
        aeval_algHom_apply,←map_mul,←r,map_mul,←aeval_algHom_apply]
    exact mul_ne_zero b e
  have nx : σ X₀≠0 := by
    intro z
    apply dx
    rw [z,map_zero,Vanishes,zero_div]
    exact zero_mem _
  obtain ⟨b,c,t,q⟩ := SigmaSpin.paired p d nx nz vx vz (h _) (h _)
  exact ⟨_,H.div_mem (pow_mem (m _) b) (pow_mem (m _) c),q,SigmaSpin.pole p d t nx nz vx dx dz⟩

#print axioms match_orders
end
end SigmaWake
