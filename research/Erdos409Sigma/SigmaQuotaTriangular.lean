import SigmaQuotaPrefix

/-! Every tested function of an earlier row has zero derivative in each later direction. -/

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
open SigmaTri (cl prior)
open SigmaVolumeModel (Hull Coordinates)
open Finset
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {I A : Type} [LinearOrder I]
variable {z : A → U u} {x c : I → U u} {f : I → Slot → U u}
variable {D : A ⊕ I → Derivation ℚ (U u) (U u)}
variable {Q R B Y P : I → ℕ → ℕ} {ε δ C : ℝ}

def act (x : I → U u) (D : A ⊕ I → Derivation ℚ (U u) (U u)) (i : I) :=
  x i • D (.inr i)

omit [LinearOrder I] in
lemma value (ax : Coordinates (Sum.elim z x) D) (i : I) : act x D i (x i)=x i := by
  have a : D (.inr i) (x i)=1 := by simpa using ax.dual (.inr i) (.inr i)
  rw [act,Derivation.smul_apply,a,smul_eq_mul,mul_one]

lemma base (ax : Coordinates (Sum.elim z x) D) (i : I) :
    ∀ t∈earlier z x i,act x D i t=0 := fun t e => by
  rw [act,Derivation.smul_apply,preceding ax i t e,smul_zero]

lemma along (ax : Coordinates (Sum.elim z x) D) (h : ∀ i j,f i j∈fieldAt z x i) :
    SigmaIncline.Along D x f (fun i j => ld (act x D i) (f i j)) := by
  intro i j hj t
  rcases hj.eq_or_lt with rfl|e
  · exact normalized (base ax _) (preceding ax _) (value ax _) (ax.ai.ne_zero (.inr _)) (h _ t)
  have b : D (.inr i) (x j)=0 := by
    simpa only [Sum.elim_inr,Sum.inr.injEq,e.ne',↓reduceIte] using ax.dual (.inr i) (.inr j)
  have a := deriv_zero_of_isAlgebraic (SigmaPitch.based _ (preceding ax i))
    (mem_acl.mp (after e (h j t)))
  change D (.inr i) (f j t)=0 at a
  simp only [ld,a,b,zero_div,mul_zero]

#print axioms act
#print axioms value
#print axioms base
#print axioms along
end
end SigmaQuota
