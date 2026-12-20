import SigmaQuotaAlternative

/-! Differential closure and proportionality on the field algebraic over a single new coordinate. -/

namespace SigmaQuota
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta hiding ratio
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (source output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaPitch (enlarge Pays)
open SigmaEcho (Response Low Control Data Motion)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}

abbrev line (E : IntermediateField ℚ (U u)) (x : U u) := (E.adjoinSet {x}).acl

lemma enters (E : IntermediateField ℚ (U u)) (x : U u) : x∈line E x :=
  le_acl _ (subset_adjoinSet E {x} (Set.mem_singleton x))

lemma lower (E : IntermediateField ℚ (U u)) (x : U u) : E≤ line E x :=
  (le_adjoinSet E _).trans (le_acl _)

lemma stable (f : ∀ t∈E,D t=0) (e : D x=x) (g : z∈line E x) : D z∈line E x := by
  apply SigmaSharp.preserve (le_acl _) _ g (mem_acl.mp g)
  intro t ht
  have a : E.adjoinSet {x}=adjoin ℚ ((E:Set (U u))∪{x}) := by
    rw [adjoinSet,restrictScalars_adjoin]
  rw [a] at ht
  apply SigmaSharp.adjoin_values (a ▸ le_acl (E.adjoinSet {x})) _ ht
  rintro w (k|rfl)
  · rw [f w k];exact zero_mem _
  rw [e];exact enters E _

lemma fixed_line (f : ∀ t∈E,D t=0) (e : D x=0) (g : z∈line E x) : D z=0 := by
  apply deriv_zero_of_isAlgebraic_adjoin (D:=SigmaPitch.based D f) (mem_acl.mp g)
  rintro w (p : w∈({x} : Set (U u)))
  rw [Set.mem_singleton_iff.mp p]
  exact e

lemma normalized {δ : Derivation ℚ (U u) (U u)}
    (f : ∀ t∈E,D t=0) (d : ∀ t∈E,δ t=0)
    (e : D x=x) (n : x≠0) (g : z∈line E x) : ld δ z=ld D z*ld δ x := by
  have h : ∀ t∈E,(δ-ld δ x • D) t=0 := fun t ht => by
    rw [Derivation.sub_apply,d _ ht,Derivation.smul_apply,f _ ht,smul_zero,sub_zero]
  have a : (δ-ld δ x • D) x=0 := by
    rw [Derivation.sub_apply,Derivation.smul_apply,e,smul_eq_mul,ld,div_mul_cancel₀ _ n,sub_self]
  have k := fixed_line h a g
  rw [Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,sub_eq_zero] at k
  rw [ld,ld,k,mul_div_assoc,mul_comm]

#print axioms line
#print axioms enters
#print axioms lower
#print axioms stable
#print axioms fixed_line
#print axioms normalized
end
end SigmaQuota
