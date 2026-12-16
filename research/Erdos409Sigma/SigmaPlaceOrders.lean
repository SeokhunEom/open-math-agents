import SigmaPlaceAvoid

/-! A unit times a power of the prime has a unique order. -/

namespace SigmaPlace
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open Polynomial
variable {F : IntermediateField (constants l) (U u)}

def invertible (u : Ultrafilter ℕ) (r : ℕ → ℕ) (x : U u) :=
  x ≠ 0 ∧ x∈place u r ∧ x⁻¹∈place u r

lemma invertible.mul (a : invertible u r x) (b : invertible u r y) :
    invertible u r (x*y) :=
  ⟨mul_ne_zero a.1 b.1,mul_mem a.2.1 b.2.1,by
    rw [mul_inv_rev];exact mul_mem b.2.2 a.2.2⟩

lemma invertible.residue (p : ∀ᶠ i in u,(r i).Prime) (a : invertible u r x) :
    x/variableAt u r ∉ place u r := fun h => oust p a.1 h a.2.2

lemma invertible.perturb (p : ∀ᶠ i in u,(r i).Prime) (a : invertible u r x)
    (b : y∈place u r) : invertible u r (variableAt u r*y+x) := by
  have e : (variableAt u r*y+x)/variableAt u r ∉ place u r := by
    intro s
    rw [add_div,mul_div_cancel_left₀ _ (prime_nz p)] at s
    exact a.residue p (by simpa only [add_sub_cancel_left] using sub_mem s b)
  have g := add_mem (mul_mem (nat_place u r r) b) a.2.1
  exact ⟨by intro t;rw [t,zero_div] at e;exact e (zero_mem _),g,
    by by_contra t;exact e (fall_mem p t g)⟩

lemma separate (p : ∀ᶠ i in u,(r i).Prime) (a : invertible u r x)
    (b : invertible u r y) (e : variableAt u r^i*x=variableAt u r^k*y) :
    i=k := by
  have order {i k : ℕ} {x y : U u} (a : invertible u r x) (b : invertible u r y)
      (e : variableAt u r^i*x=variableAt u r^k*y) : i≤k := by
    by_contra! h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [pow_succ,pow_add,mul_assoc,mul_assoc] at e
    have w := mul_left_cancel₀ (pow_ne_zero _ (prime_nz p)) e
    apply b.residue p
    rw [←w]
    convert mul_mem (pow_mem (nat_place u r r) j) a.2.1 using 1
    field_simp [prime_nz p]
  exact le_antisymm (order a b e) (order b a e.symm)

#print axioms invertible.perturb
#print axioms separate
end
end SigmaPlace
