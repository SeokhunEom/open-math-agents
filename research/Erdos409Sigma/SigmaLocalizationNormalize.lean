import SigmaLocalizationField

/-! Cancel all common powers of the next prime until the denominator is a unit. -/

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
open SigmaPlace (tangent fall_table no_inverse fall_mem)
open SigmaTables (bounded)

lemma cut (f : Window a q r b P Q) (v : variableAt u r∈bounded l)
    (h : x∈chart l a q) (k : x⁻¹∉place u r) :
    x/variableAt u r∈chart l a q := by
  rcases chart_mem.mp h with ⟨⟨p,s⟩,t⟩
  exact chart_mem.mpr ⟨⟨div_mem p f.next,div_mem s v⟩,fall_table f.prime k t⟩

lemma normalize (f : Window a q r b P Q) (v : variableAt u r∈bounded l)
    (h : x∈fractions l a q) (g : x∈place u r) :
    ∃ z∈chart l a q,z≠0 ∧ z⁻¹∈place u r ∧ x*z∈chart l a q := by
  by_cases n : x=0
  · exact ⟨1,one_mem _,one_ne_zero,by rw [inv_one];exact one_mem _,
      by rw [n,zero_mul];exact zero_mem _⟩
  obtain ⟨y,k,p,t⟩ := h
  obtain ⟨d,e⟩ := weigh l (x:=y) (chart_mem.mp k).1.2
  induction d using Nat.strong_induction_on generalizing y with
  | h d ih =>
    by_cases i : y⁻¹∈place u r
    · exact ⟨y,k,p,i,t⟩
    have s : (x*y)⁻¹∉place u r := by
      intro b
      apply i
      simpa only [mul_inv,mul_inv_cancel_left₀ n] using mul_mem g b
    obtain ⟨w,j⟩ := lighter f p i e
    refine ih (d-1) (by omega) _ (cut f v k i) (div_ne_zero p (prime_nz f.prime)) ?_ j
    rw [←mul_div_assoc]
    exact cut f v t s

#print axioms cut
#print axioms normalize
end
end SigmaLocalization
