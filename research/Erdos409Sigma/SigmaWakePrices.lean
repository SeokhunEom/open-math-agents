import SigmaWakeMotion

/-! The base and complementary factors cover all places away from the output prime. -/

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

def charts {F : Type} (t a s : F) : Slot → F
  | none => t
  | some .base => s
  | some .right => a
  | some .top => t

lemma offer {i j m y : ℕ} (q₀ : 0< i) (a₀ : 0< j) (k₀ : 0< m)
    (e : i.Coprime j) (c : i.Coprime m)
    (v : Place ℚ) (h : due y v≤0) (s t : ℚ) :
    ∃ z : Slot,due y v+fee (charts (i:ℚ) j s z) v≤ log (v.abv (charts (1:ℚ) (-m) t z)) := by
  cases v with
  | inf P =>
    have f : fee (i:ℚ) (.inf P)=0 := le_antisymm (penalty_le ..) (penalty_nonneg ..)
    exact ⟨none,by rw [charts,charts,f,add_zero,map_one,Real.log_one];exact h⟩
  | fin P =>
    by_cases d : P.abv (i:ℚ)=1
    · exact ⟨none,by rw [charts,charts,fee_zero (v:=P.place) d,add_zero,map_one,Real.log_one];exact h⟩
    have g := ord_strict (by exact_mod_cast q₀.ne' : (i:ℤ)≠0)
      (by rw [Int.cast_natCast];exact d : P.abv (((i:ℤ):ℚ))≠1)
    refine ⟨some .right,?_⟩
    rw [charts,charts,fee_zero (v:=P.place) (unit_nat g a₀ e),add_zero,map_neg_eq_map,
        show (Place.fin P).abv (m:ℚ)=1 from unit_nat g k₀ c,Real.log_one]
    exact h

#print axioms charts
#print axioms offer
end
end SigmaWake
