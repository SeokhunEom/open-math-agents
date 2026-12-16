import SigmaSavingColumns

/-! At primes of the modulus a divisible affine coordinate pays for itself. Elsewhere use the radical of the initial state. -/

namespace SigmaSaving
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open ArithmeticJacobian
variable {A I J T : Type}
variable [Fintype I] {v : FinPlace ℚ}
open SigmaRank (Cell Chart)
variable {N q a y b Q Z : ℕ}

lemma shared (v : FinPlace ℚ) (h : 0 < a) :
    fee (a:ℚ) v.place ≤ log (v.abv (1*(1/a:ℚ))) := by
  rw [one_mul]
  simpa only [SigmaExcess.income,Nat.cast_one,Place.abv_fin,sub_nonneg] using
    (SigmaExcess.initial v h (r := 1) (by simp))

lemma large_unit (m : 0 < Q) (h : 0 < ord v Q) (p : q.Prime) (t : Q < q) :
    v.abv (q:ℚ) = 1 :=
  SigmaRank.unit_nat h p.pos (p.coprime_iff_not_dvd.mpr
    (fun d => t.not_ge (Nat.le_of_dvd m d))).symm

lemma swap_root (m : 0 < Q) (h : 0 < ord v Q) (p : q.Prime)
    (t : Q < q) (z : 0 < Z) :
    fee (Z:ℚ) v.place ≤ log (v.abv ((q*Q:ℚ)*(1 / (Q*Z)))) := by
  have l := SigmaExcess.initial v z (large_unit m h p t)
  have r : (q*Q:ℚ)*(1 / (Q*Z)) = q/Z := by
    have a : (Q:ℚ) ≠ 0 := by positivity
    have b : (Z:ℚ) ≠ 0 := by positivity
    field_simp
  rw [r]
  exact sub_nonneg.mp l

lemma keep_root (u : v.abv (Q:ℚ) = 1) (h : 0 < q) (p : 0 < a) :
    fee ((a:ℚ)*q^2) v.place ≤ log (v.abv ((q*Q:ℚ)*(1/(a*q^2)))) := by
  have l : fee ((a*q^2:ℕ):ℚ) v.place ≤ fee ((a*q:ℕ):ℚ) v.place := by
    by_cases e : v.abv ((a*q:ℕ):ℚ) = 1
    · have d : a*q^2 ∣ (a*q)^2 := ⟨a,by ring⟩
      rw [fee_zero (v := v.place) (SigmaRank.covers v d e)]
      exact fee_nn ..
    rw [fee_eq (v := v.place) e]
    exact penalty_le ..
  have r : (q*Q:ℚ)*(1/(a*q^2)) = Q/((a*q:ℕ):ℚ) := by
    push_cast
    field_simp
  rw [r,←Nat.cast_pow,←Nat.cast_mul]
  exact l.trans (sub_nonneg.mp (SigmaExcess.initial v (Nat.mul_pos p h) u))

#print axioms shared
#print axioms large_unit
#print axioms swap_root
#print axioms keep_root
end
end SigmaSaving
