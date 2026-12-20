import SigmaCoarseRing

/-! An element survives in the residue field exactly when it has an inverse in the coarsened ring. -/

namespace SigmaCoarse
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}

def A (p : ℕ) [Fact p.Prime] (l : Tendsto N u atTop) : ValuationSubring (U u) :=
  ValuationSubring.ofSubring (localRing p l) (by
    intro x
    by_cases v : ∀ᶠ i in u,padicNorm p (x.rep i)≤1
    · exact Or.inl (cheap l v)
    right
    change Cheap p u N (x⁻¹).rep
    rw [←mk_rep x,←mk_inv,cheap_mk]
    apply cheap l
    filter_upwards [Ultrafilter.eventually_not.mpr v] with i h
    have k := le_of_not_ge h
    change padicNorm p ((x.rep i)⁻¹) ≤ _
    rw [←one_div,padicNorm.div,padicNorm.one]
    exact div_le_self zero_le_one k)

abbrev L (p : ℕ) [Fact p.Prime] (l : Tendsto N u atTop) :=
  IsLocalRing.ResidueField (A p l)
abbrev res (p : ℕ) [Fact p.Prime] (l : Tendsto N u atTop) :=
  IsLocalRing.residue (A p l)

lemma mkA (l : Tendsto N u atTop) (a : ℕ → ℚ) :
    liftQ u a ∈ A p l ↔ Cheap p u N a := cheap_mk a

lemma repr (x : A p l) : Cheap p u N (x.val.rep) := x.property

lemma vanish (x : A p l) : res p l x=0 ↔ ¬IsUnit x :=
  (IsLocalRing.residue_eq_zero_iff x).trans (IsLocalRing.mem_maximalIdeal x)

lemma nonzero (x : A p l) :
    res p l x ≠ 0 ↔ x.val≠0 ∧ (x.val)⁻¹ ∈ A p l := by
  rw [ne_eq,vanish,not_not]
  constructor
  · intro h
    have a : x.val≠0 := fun e => h.ne_zero (Subtype.ext e)
    obtain ⟨y,e⟩ := isUnit_iff_exists_inv.mp h
    have z : x.val * y.val=1 := congrArg Subtype.val e
    exact ⟨a,by rw [inv_eq_of_mul_eq_one_right z];exact y.property⟩
  · rintro ⟨e,m⟩
    exact isUnit_iff_exists_inv.mpr ⟨⟨_,m⟩,Subtype.ext (mul_inv_cancel₀ e)⟩

#print axioms mkA
#print axioms repr
#print axioms vanish
#print axioms nonzero
end
end SigmaCoarse
