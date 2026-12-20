import SigmaWakePrices

/-! Choose a common menu of logarithmic charts at all places. -/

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

lemma Transition.assemble (r : Pays u y z s) :
    ∀ᶠ i in u,Admits (charts (N u q) (N u a) z)
      (charts (1:U u) (-k) s) i (log (y i:ℝ)) := by
  have h : ∀ᶠ i in u,(1:ℚ)=(1:U u).rep i := mk_eq_iff.mp (map_one (liftQ u))
  have t : ∀ᶠ i in u,-(k:ℚ)=(-(k:U u)).rep i := mk_eq_iff.mp (by
    let j := (liftQ u).comp (Pi.constRingHom ℕ ℚ)
    exact (map_neg j (k:ℚ)).trans (congrArg Neg.neg (map_natCast j k)))
  have e (x : ℕ → ℕ) : ∀ᶠ n in u,(x n:ℚ)=(N u x).rep n := mk_eq_iff.mp rfl
  unfold Pays at r
  filter_upwards [r,g.cop,g.unit,h,t,e a,e q] with i m b d j u₀ x₀ q₀
  have cp (v : Slot) : (charts (N u q) (N u a) z v).rep i=
      charts (q i:ℚ) (a i) (z.rep i) v := by
    rcases v with _|(_|_|_) <;> simp only [charts,x₀,q₀]
  have cr (v : Slot) : (charts (1:U u) (-k) s v).rep i=
      charts (1:ℚ) (-k) (s.rep i) v := by
    rcases v with _|(_|_|_) <;> simp only [charts,j,u₀]
  refine ⟨_,earnings _,fun v => ?_⟩
  by_cases c : 0< due (y i) v
  · cases v with
    | inf P => rw [at_infinity] at c; exact (lt_irrefl _ c).elim
    | fin P =>
      rw [at_prime] at c ⊢
      exact ⟨some .base,m P c⟩
  obtain ⟨v',g'⟩ := offer b.1 b.2.1 g.power b.2.2 d v (le_of_not_gt c) (z.rep i) (s.rep i)
  exact ⟨v',by rw [cp,cr];exact g'⟩

#print axioms Transition.assemble
end
end SigmaWake
