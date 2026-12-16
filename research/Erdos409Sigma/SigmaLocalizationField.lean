import SigmaLocalizationDecrease

/-! Fractions of bounded table-denominator functions in a surface field. -/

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

def chart (l : Tendsto N u atTop) (a q : ℕ → ℕ) : Subalgebra (constants l) (U u) :=
  (belongs l a q).toSubalgebra ⊓ (SigmaTables.bounded l).toSubalgebra ⊓ ringAt l

lemma chart_mem : x∈chart l a q ↔
    (x∈belongs l a q ∧ x∈SigmaTables.bounded l) ∧ x∈ringAt l := Iff.rfl

def fractions (l : Tendsto N u atTop) (a q : ℕ → ℕ) :
    IntermediateField (constants l) (U u) where
  carrier := {t | ∃ y∈chart l a q,y≠0 ∧ t*y∈chart l a q}
  algebraMap_mem' := fun x => ⟨1,one_mem _,one_ne_zero,by
    rw [mul_one];exact (chart l a q).algebraMap_mem x⟩
  mul_mem' := by
    rintro x y ⟨s,h,g,t⟩ ⟨w,p,e,r⟩
    exact ⟨s*w,mul_mem h p,mul_ne_zero g e,by rw [mul_mul_mul_comm];exact mul_mem t r⟩
  add_mem' := by
    rintro x y ⟨s,h,g,t⟩ ⟨w,p,e,r⟩
    refine ⟨s*w,mul_mem h p,mul_ne_zero g e,?_⟩
    rw [add_mul,←mul_assoc,←mul_assoc,mul_right_comm y]
    exact add_mem (mul_mem t p) (mul_mem r h)
  inv_mem' := by
    rintro x ⟨s,h,g,t⟩
    by_cases n : x=0
    · exact ⟨1,one_mem _,one_ne_zero,by rw [n,inv_zero,zero_mul];exact zero_mem _⟩
    exact ⟨x*s,t,mul_ne_zero n g,by rwa [inv_mul_cancel_left₀ n]⟩

lemma includes (h : x∈chart l a q) : x∈fractions l a q :=
  ⟨1,one_mem _,one_ne_zero,by rwa [mul_one]⟩

#print axioms fractions
#print axioms includes
end
end SigmaLocalization
