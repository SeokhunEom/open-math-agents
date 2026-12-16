import SigmaPivotsSelection

/-! One plane equation covers every starting pair whose four bases lie on a prescribed line. The degree is absolute. -/

namespace SigmaPivots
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
open SigmaSieve (Chain)
open MvPolynomial

abbrev Packet (N : ℕ) (p : Marks) :=
  {z : (ℕ → ℕ) × (ℕ → ℕ) // Chain N 3 z.2 z.1 ∧ Pins p z.1}

def Law (d N : ℕ) (p : Marks) :=
  ∃ P : MvPolynomial Bool ℚ, P ∈ restrictDegree Bool ℚ d ∧ P ≠ 0 ∧
    ∀ q a,Chain N 3 a q → Pins p q → aeval (SigmaPaint.point (point q a)) P=0

lemma free {d N : ℕ} {p : Marks} (h : ¬ Law d N p) :
    SigmaWide.Wide (fun z : Packet N p => point z.1.1 z.1.2) d := by
  intro P b c
  by_contra! a
  exact h ⟨P,b,c,fun q r e f => a ⟨(q,r),e,f⟩⟩

lemma filled {d N : ℕ} {p : Marks} (h : ¬ Law d N p) : Nonempty (Packet N p) := by
  have w : (1 : MvPolynomial Bool ℚ) ∈ restrictDegree Bool ℚ d := by
    rw [mem_restrictDegree]
    simp
  obtain ⟨z,_⟩ := free h 1 w one_ne_zero
  exact ⟨z⟩

theorem equation : ∃ d : ℕ,∀ N ≥ d,∀ p : Marks,Short N p → Law d N p := by
  by_contra! h
  choose lvl v p r g using h
  let T n := Packet (lvl n) (p n)
  let : ∀ n,Nonempty (T n) := fun n => filled (g n)
  exact avoidable (T:=T) v r (fun _ z => z.1.1) (fun _ z => z.1.2)
    (fun _ z => z.2.1) (fun _ z => z.2.2) (fun n => free (g n))

#print axioms free
#print axioms filled
#print axioms equation
end
end SigmaPivots
