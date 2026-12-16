import SigmaTablesDisjoint
import SigmaSavingUniform

/-! Read a moving equation with bounded individual degrees on one common monomial set. -/

namespace SigmaTables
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
open MvPolynomial SigmaPaint
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ}
variable {f : ℕ → H → ℕ} {p : MvPolynomial H ℚ} {V : ℕ → Finset (MvPolynomial H ℚ)}

def exps (H : Type) [Fintype H] (d : ℕ) : Finset (H →₀ ℕ) :=
  univ.image fun t => (powers H d t).val

lemma support_le (h : p∈restrictDegree H ℚ d) : p.support ⊆ exps H d := by
  intro i e
  let j : {w : H →₀ ℕ | ∀ s,w s≤d} := ⟨i,(mem_restrictDegree _ _ _).mp h _ e⟩
  exact mem_image.mpr ⟨(powers H d).symm j,mem_univ _,
    congrArg Subtype.val ((powers H d).apply_symm_apply j)⟩

lemma expansion (h : p∈restrictDegree H ℚ d) (x : H → ℚ) :
    ∑ i∈exps H d, p.coeff i * i.prod (fun j n => x j ^ n) = aeval x p := by
  have h₁ : ∑ i∈exps H d,monomial i (p.coeff i)=p := by
    rw [←sum_subset (support_le h)]
    · exact p.as_sum.symm
    intro i _ t
    have z : p.coeff i=0 := notMem_support_iff.mp t
    rw [z,map_zero]
  conv_rhs => rw [←h₁,map_sum]
  apply sum_congr rfl
  intro i _
  simp [aeval_monomial]

lemma witness (h : p∈restrictDegree H ℚ d) (n : p≠0) :
    ∃ i∈exps H d,p.coeff i≠0 := by
  obtain ⟨i,e⟩ := support_nonempty.mpr n
  exact ⟨i,support_le h e,mem_support_iff.mp e⟩

#print axioms support_le
#print axioms expansion
#print axioms witness
end
end SigmaTables
