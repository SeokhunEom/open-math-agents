import SigmaLocalizationDescend

/-! The residue field captures the relative algebraic closure of a transverse fraction. -/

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

variable (f : Window a q r b P Q) (v : variableAt u r∈bounded l)
    (h : x∈fractions l a q) (g : x∈place u r)
    (e : tangent r P Q x≠0) (b₀ : (tangent r P Q x)⁻¹∈place u r)

include f v h e b₀

theorem avoid (p : Polynomial (constants l)) (n : p≠0) :
    aeval x p/variableAt u r ∉ place u r := by
  intro s
  by_cases h₁ : p.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero h₁] at n s
    rw [aeval_C] at s
    have j : p.coeff 0≠0 := fun z => n (by rw [z,map_zero])
    have g : (p.coeff 0 : U u)≠0 := Subtype.coe_ne_coe.mpr j
    apply no_inverse f.prime
    change (p.coeff 0 : U u)/variableAt u r∈place u r at s
    simpa only [div_eq_mul_inv,inv_mul_cancel_left₀ g] using
      mul_mem (f.constant_inv (p.coeff 0).property) s
  exact avoid (derivative p) (derivative_ne_zero.mpr h₁) (derive f v h e b₀ p s)
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt h₁

include g

lemma inverse_eval (p : Polynomial (constants l)) :
    (aeval x p)⁻¹∈place u r := by
  by_cases n : p=0
  · rw [n,map_zero,inv_zero];exact zero_mem _
  by_contra t
  exact avoid f v h e b₀ p n (fall_mem f.prime t (evaluated (fun _ => f.constant) g p))

lemma line (k : y∈adjoin (constants l) {x}) : y∈place u r := by
  obtain ⟨p,w,rfl⟩ := (mem_adjoin_simple_iff _ _).mp k
  rw [div_eq_mul_inv]
  exact mul_mem (evaluated (fun _ => f.constant) g p) (inverse_eval f v h g e b₀ w)


theorem integral (k : IsAlgebraic (adjoin (constants l) {x}) y) : y∈place u r :=
  closed f.prime (fun _ => line f v h g e b₀) k

#print axioms avoid
#print axioms inverse_eval
#print axioms line
#print axioms integral
end
end SigmaLocalization
