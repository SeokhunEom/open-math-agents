import SigmaOrderedExponent

/-! A fixed equation in D+1 arbitrary observations when all square primes exceed the threshold of exponent 5/(D+1) by a fixed margin. -/

namespace SigmaOrdered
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
open SigmaUltralog (Z N)
open SigmaRank (Run Tag Difference readAt)
open SigmaSaving (starts first initial input output atStep)
variable {I : Type} {D₀ h m M B : ℕ} {q a : ℕ → ℕ}
open MvPolynomial
open SigmaSieve (Chain)
variable {U : ℕ}
variable {P R : ℕ}

theorem large_factors (mp : 0 < m) (p : R < P) (r : 0 < R)
    (k : 5*R < (D₀+1)*P) :
    ∃ f : MvPolynomial (Fin (D₀+1)) ℚ, f ≠ 0 ∧ ∀ M ≥ 2^(10*R), ∀ q a,
      Chain M m a q → (∀ i ≤ m,M^P ≤ q i^R) →
        ∀ t : Tags D₀ m,eval (observe q a t) f = 0 := by
  obtain ⟨f,n,v⟩ := all_levels D₀ m (show 0 < 2*P by omega)
  refine ⟨f,n,?_⟩
  intro M b q a e l t
  have h : 256 ≤ M :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ 10*R by omega)).trans b
  obtain ⟨U,le,low,fine⟩ := make_scale p r k b
  exact v U q a (raise_low mp h e le (fun i j => low _ (l i j)) fine) t

theorem three (mp : 0 < m) (r : 0 < R) (k : 5*R < 3*P) :
    ∃ f : MvPolynomial (Fin 3) ℚ, f ≠ 0 ∧ ∀ M ≥ 2^(10*R), ∀ q a,
      Chain M m a q → (∀ i ≤ m,M^P ≤ q i^R) →
        ∀ t : Tags 2 m,eval (observe q a t) f = 0 :=
  large_factors (D₀:=2) mp (show R < P by omega) r k

#print axioms large_factors
#print axioms three
end
end SigmaOrdered
