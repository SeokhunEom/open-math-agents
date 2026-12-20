import SigmaWakePair

/-! At a critical output the residue of the moving coordinate cannot be zero. -/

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

lemma fiber (p : ∀ᶠ i in u,(y i).Prime) (d : Tendsto y u atTop)
    (r : ∀ w,φ w=0 ↔ Vanishes u y (σ w))
    (m : ∀ w,σ w∈H) (h : ∀ w,σ w∈small (rate_top d))
    (b : φ T≠0 ∨ φ A≠0) (u₀ : 0< k) (g : test k P≠0)
    (s : Transcendental ℚ (σ A*σ T^k))
    (f : D (σ A*σ T^k)=0) (j : D (σ T)=σ T) (e : D (σ A)=-(k:U u)*σ A)
    (a : Vanishes u y ((σ A+1)*aeval (σ T) P-1))
    (v : Vanishes u y (D ((σ A+1)*aeval (σ T) P-1))) :
    ∃ z∈H,invertible u y z ∧ ld D z∉place u y := by
  have w : (φ A+1)*aeval (φ T) P=1 := by
    rw [←sub_eq_zero,aeval_algHom_apply,←map_one φ,←map_add,←map_mul,←map_sub,r,
      map_sub,map_mul,map_add,map_one,←aeval_algHom_apply]
    exact a
  have n : -(k:R)*φ A*aeval (φ T) P+(φ A+1)*(aeval (φ T) (derivative P)*φ T)=0 := by
    rw [aeval_algHom_apply,aeval_algHom_apply,←map_one φ,←map_natCast φ,←map_neg,
      ←map_mul,←map_mul,←map_add,←map_mul,←map_mul,←map_add,r]
    simp only [map_sub,D.map_one_eq_zero,sub_zero,Derivation.leibniz,map_add,add_zero,
      D.map_aeval,e,j,smul_eq_mul] at v
    simp only [map_mul,map_add,map_neg,map_natCast,map_one,←aeval_algHom_apply]
    rwa [mul_comm _ (aeval (σ T) P),add_comm]
  have t : φ T≠0 := by
    intro k₀
    have a₀ := b.resolve_left (not_not.mpr k₀)
    have P₀ := right_ne_zero_of_mul_eq_one w
    rw [k₀,mul_zero,mul_zero,add_zero] at n
    rw [k₀] at P₀
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr u₀.ne')) a₀) P₀ n
  obtain ⟨t₁,t₂⟩ := critical g w n
  exact match_orders (W:=A*T^k) p d r m h (by rwa [map_mul,map_pow]) t₁ t
    (by rwa [map_mul,map_pow]) (by rwa [map_mul,map_pow]) j

#print axioms fiber
end
end SigmaWake
