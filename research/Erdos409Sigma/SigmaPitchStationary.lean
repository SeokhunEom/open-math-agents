import SigmaPitchDescent

/-! Constant logarithmic slope forces an explicit power ratio over the earlier coordinates. -/

namespace SigmaPitch
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaRank (ld_mul)
open IntermediateField
variable {K : Type} [Field K] [CharZero K] {s : ℚ} {q r a z : K}
variable (δ : Derivation ℚ K K)
open Finset
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {E : IntermediateField ℚ K} {c : K}
variable {u : Ultrafilter ℕ} {B : IntermediateField ℚ (U u)} {x y t : U u}
variable {D : Derivation ℚ (U u) (U u)}

theorem rational (h : ∀ z∈B,D z=0) (n : x≠0) (m : y≠0) (v : D x=x)
    (e : y∈(B.adjoinSet {x}).acl) (p : D (ld D y)=0) :
    ∃ s : ℚ,ld D y=(s:U u) := by
  by_contra! o
  let F := SigmaSpin.fixedPart D ⊤
  let C := F.toIntermediateField fun a => by
    rw [show algebraMap ℚ (U u) a=(a:U u) by simp]
    exact SubfieldClass.ratCast_mem F a
  have hc : ld D y∈C := ⟨Subfield.mem_top _,p⟩
  have hs : ∀ z∈C,D z=0 := fun _ d => d.2
  have sub : B≤ C := fun z a => ⟨Subfield.mem_top _,h z a⟩
  exact dependent e ((independent D hs hc o n m v rfl).mono_base sub)

theorem stationary (h : ∀ z∈B,D z=0) (n : x≠0) (m : y≠0) (v : D x=x)
    (e : y∈(B.adjoinSet {x}).acl) (p : D (ld D y)=0) :
    ∃ s : ℚ,ld D y=(s:U u) ∧ chord s x y∈B.acl := by
  obtain ⟨s,z⟩ := rational h n m v e p
  have i : x∈(B.adjoinSet {x}).acl := le_acl _ (subset_adjoinSet _ _ rfl)
  have a : chord s x y∈(B.adjoinSet {x}).acl := div_mem (pow_mem e _) (zpow_mem i _)
  refine ⟨s,z,descent D h (v.symm ▸ n) a ((deriv_chord D n m).mpr ?_)⟩
  rw [show ld D x=1 by rw [ld,v,div_self n],mul_one,z]

#print axioms rational
#print axioms stationary
end
end SigmaPitch
