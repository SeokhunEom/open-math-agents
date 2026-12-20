import SigmaPitchChanging

/-! A purely integral common band implies the archimedean size conditions for each fixed slope. -/

namespace SigmaPitch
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
open Finset IntermediateField
open SigmaTall (Step Slot field items)
open SigmaTables (constants Broad)
variable {u : Ultrafilter ℕ} {V L r : ℕ → ℕ} {l : Tendsto V u atTop} {w n k : ℕ}

open SigmaCargo (Scale Mark root Paid seed past tack past_prev past_last prev last count seed_tack read)


open SigmaCargo (Pair pairs normal)
open SigmaSpin (Room)
variable {T : Set (U u)} {x a q y b : ℕ → ℕ} {s : ℚ}
open SigmaTables (constantField)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaPlace (prime_nz)
variable {z r₀ : U u} {D : Derivation ℚ (U u) (U u)}
open SigmaSpin (level threshold Band)
variable {M : ℕ → ℕ}

lemma narrow {m q L : ℕ} {S : ℝ} (e : S^(L+1)=(m:ℝ)) (n : 0≤ S)
    (g : m≤ q) (k : q^(L+1) ≤ m^(L+2)) : Band S L q := by
  refine ⟨e.trans_le (by exact_mod_cast g),?_⟩
  apply le_of_pow_le_pow_left₀ (by omega : L+1≠0) (pow_nonneg n _)
  rw [←pow_mul,mul_comm (L+2),pow_mul,e]
  exact_mod_cast k

lemma room {m p q r : ℕ} (big : (max 4 (threshold (s:ℂ)))^(level s+1)<(m:ℝ))
    (d : p≠q) (f : p≠r) (g : q≠r)
    (ap : m≤ p) (aq : m≤ q) (ar : m≤ r)
    (bp : p^(level s+1)≤ m^(level s+2))
    (bq : q^(level s+1)≤ m^(level s+2))
    (br : r^(level s+1)≤ m^(level s+2)) : Room s p q r := by
  let S := (m:ℝ)^((↑(level s+1:ℕ):ℝ)⁻¹)
  have n : 0≤ S := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have e : S^(level s+1)=(m:ℝ) :=
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega : level s+1≠0)
  have z : max 4 (threshold (s:ℂ))< S := by
    by_contra! h
    exact big.not_ge (e.symm.trans_le (pow_le_pow_left₀ n h _))
  exact ⟨S,(max_lt_iff.mp z).1,(max_lt_iff.mp z).2,narrow e n ap bp,
    narrow e n aq bq,narrow e n ar br,d,f,g⟩

#print axioms narrow
#print axioms room
end
end SigmaPitch
