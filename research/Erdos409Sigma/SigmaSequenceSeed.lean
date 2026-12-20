import SigmaSequenceInsert

/-! The negligible-height field together with one integer of polynomial size has bounded cost. -/

namespace SigmaSequence
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta hiding ratio
open SigmaUltralog hiding source
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaLookup (rate rate_top)
open Real (log)
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {n k m j : ℕ} {ε δ C : ℝ}
open IntermediateField OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaTri (cl prior)
open SigmaContact (source output G)
open SigmaQuota (earlier fieldAt line Replaces Cells Family primes enters lower)
open SigmaParcel (Affordable Budget Fits price available)
variable {I A : Type} [LinearOrder I]
variable {S T W : Set (U u)} {x c : I → U u} {z : A → U u}
variable {Q R B Y P : I → ℕ → ℕ} {E F : IntermediateField ℚ (U u)}
variable {a b : U u} {q r : ℕ → ℕ} {v : ℝ}

open SigmaLookup (Base)
variable {X : ℕ → ℕ}

lemma seed (l : Tendsto M u atTop) (h : ∀ᶠ j in u,0< X j ∧ X j≤ M j^n) :
    Fuel l (insert (N u X) (Base l : Set (U u))) n := by
  have v : ∀ᶠ j in u,height ((N u X).rep j) ≤ n*rate M j ∧
      cost ((N u X).rep j) ≤ n*rate M j := by
    filter_upwards [h,eventually_rep_mk u (fun i => (X i:ℚ))] with j a e
    rw [show (N u X).rep j=(X j:ℚ) from e,log_nat a.1.ne']
    have k := Real.log_le_log (by exact_mod_cast a.1 : (0:ℝ)< X j) (Nat.cast_le.mpr a.2)
    rw [Nat.cast_pow,Real.log_pow] at k
    exact ⟨k,(cost_rad a.1).trans ((log_le_nat (show 0<rad (X j) from Nat.radical_pos _)
      (Nat.le_of_dvd a.1 UniqueFactorizationMonoid.radical_dvd_self)).trans k)⟩
  simpa only [zero_add] using (zero_fuel l).insert (a:=N u X)
    (mem_bddHeight.mpr ⟨(n:ℝ),v.mono fun _ e => e.1⟩) (Nat.cast_nonneg n) (v.mono fun _ e => e.2)

#print axioms seed
end
end SigmaSequence
