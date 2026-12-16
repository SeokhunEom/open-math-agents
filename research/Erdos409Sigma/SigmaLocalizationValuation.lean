import SigmaTableFactorRigidity

/-! At a moving prime, a rational function or its inverse is regular. -/

namespace SigmaLocalization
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}
open SigmaPlace (Window place mem_place prime_nz clear_mk)
open SigmaSharp (belongs)
open SigmaTables (Partial)
open Polynomial
variable {P Q : Partial l} {s : U u} {F : IntermediateField (constants l) (U u)}

lemma valuation (p : ∀ᶠ i in u,(r i).Prime) (h : x∉place u r) : x⁻¹∈place u r := by
  rw [←mk_rep x,←mk_inv]
  apply (clear_mk _ _).mpr
  filter_upwards [p,Ultrafilter.eventually_not.mpr (mt mem_place.mpr h)] with i j e
  have v : r i ∣ (x.rep i).den := by rwa [j.coprime_iff_not_dvd,not_not] at e
  have s := (x.rep i).reduced.symm.of_dvd_left v
  change (r i).Coprime ((x.rep i)⁻¹).den
  rw [Rat.den_inv]
  split
  · exact Nat.coprime_one_right _
  exact s

lemma closed (p : ∀ᶠ i in u,(r i).Prime) (h : ∀ t∈F,t∈place u r)
    (e : IsAlgebraic F x) : x∈place u r := by
  by_contra b
  have a := valuation p b
  have k : x ∈ (adjoin F ({x⁻¹} : Set (U u))).toSubalgebra := by
    simpa using inv_mem (mem_adjoin_simple_self F x⁻¹)
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic e.inv] at k
  suffices q : ∀ y ∈ Algebra.adjoin F ({x⁻¹} : Set (U u)),y ∈ place u r from b (q x k)
  intro y d
  induction d using Algebra.adjoin_induction with
  | mem t i => rw [Set.mem_singleton_iff.mp i];exact a
  | algebraMap y => exact h _ y.property
  | add _ _ _ _ s t => exact add_mem s t
  | mul _ _ _ _ s t => exact mul_mem s t

#print axioms valuation
#print axioms closed
end
end SigmaLocalization
