import SigmaCellScaled

/-! Two consecutive transitions exclude a tangent on which all six entries vary affinely. -/

namespace SigmaCell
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
open SigmaTables (localField plain_le)
open SigmaGenericPair (pair column atPoint evaluate)
variable {I J K H : Type} {B : ℕ → ℕ} {c : ℕ → J} {f : ℕ → I} {t : ℕ → K}
variable {a q r p x y : ℕ → ℕ} {d n m k : ℕ}
open SigmaSharp (Walk belongs source_mem)
open SigmaTables (Partial)
variable {P Q : Partial l} {b z d₀ : ℕ → ℕ} {A R : ℕ → ℕ → ℕ}

lemma constant_source (w : Walk a q r b z d₀ P Q)
    {D : Tangent l c} (h : D (variableAt u q)=0) (k : D (variableAt u r)=0) :
    D (variableAt u a)=0 := by
  let E := D.restrictScalars (constants l)
  have v := SigmaSharp.coordinates w.basis w.next E
  change D (variableAt u r)=D (variableAt u a)*P (variableAt u r)+
    D (variableAt u q)*Q (variableAt u r) at v
  rw [k,h,zero_mul,add_zero] at v
  exact (mul_eq_zero.mp v.symm).resolve_right w.toPatch.moving

lemma straight (w : Walk a q r b z d₀ P Q)
    (D : Tangent l c)
    (h : ∀ y : ℕ → ℕ,variableAt u y∈belongs l a q → Framed u N B c p y →
      D (D (variableAt u y))=0)
    (i : Framed u N B c p a) (j : Framed u N B c p q)
    (k : Framed u N B c p b) (m : Framed u N B c p r)
    (s : Framed u N B c p d₀) (t : Framed u N B c p z) :
    D (variableAt u a)=0 ∧ D (variableAt u q)=0 := by
  obtain ⟨g,f⟩ := SigmaSharp.roofs (D.restrictScalars (constants l)) w.step w.step'
    (h a (source_mem l a q true) i) (h q (source_mem l a q false) j) (h b w.b_mem k)
    (h r w.next m) (h d₀ w.c_mem s) (h z w.next' t)
  exact ⟨constant_source w (D:=D) g f,g⟩

#print axioms constant_source
#print axioms straight
end
end SigmaCell
