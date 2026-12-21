import SigmaLarchPaper
import SigmaChestnutPaper
import SigmaLocalUnits
import SigmaBayExclusion

/-! Exact classification of algebraic signed monomials at a fifth-power sample. -/

/-! Units are constants, and evaluation of polynomials preserves regularity and the derivative. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
variable {L : Type} [Field L] [Algebra ℚ L] {j : L →+* U u}
variable {r z₀ e f : regular l}

lemma units (r : regular l) (h : IsUnit r) : r.val∈Base l := by
  obtain ⟨x,p⟩ := h.exists_right_inv
  have e : r.val*x.val=1 := congrArg Subtype.val p
  exact SigmaLocal.small_unit r.property (by rw [inv_eq_of_mul_eq_one_right e];exact x.property)

lemma regular_polynomial (l : Tendsto V u atTop) (a : ℕ → ℕ) (g : Polynomial (baseField l)) :
    aeval (N u a) g∈regular l := by
  induction g using Polynomial.induction_on' with
  | add _ _ h k => rw [map_add];exact add_mem h k
  | monomial n t =>
    rw [aeval_monomial]
    exact mul_mem ((regular l).algebraMap_mem (⟨t.val,t.property⟩ : Base l))
      (pow_mem (SigmaDenominators.nat_mem l a) n)

lemma chain (h : Direction l a P) (g : Polynomial (baseField l)) :
    P (aeval (N u a) g)=aeval (N u a) (derivative g) := by
  have b : ∀ t∈baseField l,P t=0 := fun t p => h.fix _ (SigmaTables.initial l p)
  have e := (SigmaPitch.based P b).map_aeval g (N u a)
  change P (aeval (N u a) g)=aeval (N u a) (derivative g) • P (N u a) at e
  rwa [h.unit,smul_eq_mul,mul_one] at e

#print axioms units
#print axioms regular_polynomial
#print axioms chain
end
end SigmaPoplar

/-! Record an embedded curve field over the negligible constants and its compatible derivation. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
variable {L : Type} [Field L] [Algebra ℚ L] {j : L →+* U u}
variable {r z₀ e f : regular l}
variable [Algebra (baseField l) L] [Algebra (Polynomial (baseField l)) L]
variable {D : Derivation ℚ L L}

structure Curve (l : Tendsto V u atTop) (a : ℕ → ℕ)
    (P : Derivation ℚ (U u) (U u)) {L : Type} [Field L] [Algebra ℚ L]
    [Algebra (baseField l) L] [Algebra (Polynomial (baseField l)) L]
    (j : L →+* U u) (D : Derivation ℚ L L) : Prop where
  dir : Direction l a P
  mem : ∀ x,j x∈base l a
  constants : ∀ t : baseField l,j (algebraMap (baseField l) L t)=t.val
  eval : ∀ g : Polynomial (baseField l),j (algebraMap (Polynomial (baseField l)) L g)=aeval (N u a) g
  agree : ∀ x,j (D x)=P (j x)

lemma Curve.bounded (h : Curve l a P j D) (x : L) : j x∈small (rate_top l) :=
  SigmaDune.small_base (SigmaChestnut.finite h.dir.seed) (h.mem x)

lemma Curve.evaluate (h : Curve l a P j D) : j (algebraMap (Polynomial (baseField l)) L X)=N u a := by
  rw [h.eval,aeval_X]

lemma Curve.constants_in (h : Curve l a P j D) (x : U u) (p : x∈Base l) : x∈j.range :=
  ⟨_,h.constants ⟨x,p⟩⟩

lemma Curve.diff (h : Curve l a P j D) (g : Polynomial (baseField l)) : D (algebraMap (Polynomial (baseField l)) L g)=algebraMap (Polynomial (baseField l)) L (derivative g) := by
  apply j.injective
  rw [h.agree,h.eval,h.eval,chain h.dir]

#print axioms Curve
#print axioms Curve.bounded
#print axioms Curve.evaluate
#print axioms Curve.constants_in
#print axioms Curve.diff
end
end SigmaPoplar

/-! The valuation lower bound and regularity hold on the complete module over the integral closure. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
variable {L : Type} [Field L] [Algebra ℚ L] {j : L →+* U u}
variable {r z₀ e f : regular l}
variable [Algebra (baseField l) L] [Algebra (Polynomial (baseField l)) L]
variable {D : Derivation ℚ L L}
variable {B : Type} [CommRing B] [Algebra (Polynomial (baseField l)) B] [Algebra B L]
  [IsScalarTower (Polynomial (baseField l)) B L] [Module.Free (Polynomial (baseField l)) B]
  [Module.Finite (Polynomial (baseField l)) B]

lemma Curve.all (h : Curve l a P j D) (b : B) :
    j (algebraMap B L b)∈regular l := by
  apply SigmaChestnut.integral (A:=Polynomial (baseField l)) (l:=l) (j.comp (algebraMap B L)) _ (fun _ => h.bounded _) b
  intro t
  rw [RingHom.comp_apply,←IsScalarTower.algebraMap_apply (Polynomial (baseField l)) B L,h.eval]
  exact regular_polynomial l a t

theorem Curve.lower (h : Curve l a P j D) {z : L}
    (t : z∈Submodule.span B (Set.range fun b => D (algebraMap B L b))) (n : z≠0) :
    1< value V (j z)*value V (j (algebraMap (Polynomial (baseField l)) L X)) := by
  rw [h.evaluate]
  have p := h.dir.combined j D h.all (fun _ => h.mem _) h.agree t
  exact SigmaChestnut.test h.dir.seed p (h.bounded z) ((map_ne_zero_iff j j.injective).mpr n)

#print axioms Curve.all
#print axioms Curve.lower
end
end SigmaPoplar

/-! Trace approximation applied to the arithmetic valuation recovers the complementary factor on the curve. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
variable {L : Type} [Field L] [Algebra ℚ L] {j : L →+* U u}
variable {r z₀ e f : regular l}
variable [Algebra (baseField l) L] [Algebra (Polynomial (baseField l)) L]
variable {D : Derivation ℚ L L}
variable {B : Type} [CommRing B] [Algebra (Polynomial (baseField l)) B] [Algebra B L]
  [IsScalarTower (Polynomial (baseField l)) B L] [Module.Free (Polynomial (baseField l)) B]
  [Module.Finite (Polynomial (baseField l)) B]
variable [Algebra (baseField l) B] [IsScalarTower (baseField l) B L]
  [IsDedekindDomain B] [Algebra.IsIntegral (Polynomial (baseField l)) B] [Algebra ℚ B]
  [IsFractionRing B L] [IsIntegralClosure B (Polynomial (baseField l)) L]

include B in
theorem Curve.recover (K : Type) [Field K] [Algebra (Polynomial (baseField l)) K] [Algebra K L]
    [IsScalarTower (Polynomial (baseField l)) K L] [IsFractionRing (Polynomial (baseField l)) K]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [CharZero K]
    (h : Curve l a P j D)
    (v : N u a=r.val*z₀.val^2) (n : z₀≠0)
    (p : IsCoprime r (e*f)) (q : z₀∣e*f) (w : IsCoprime e f)
    (m : ∃ y : L,j y*f.val=e.val) : r.val∈j.range := by
  let ν := valuation (l:=l) j h.bounded
  let S := Submodule.span B (Set.range fun b => D (algebraMap B L b))
  let ψ : B →+* regular l := (j.comp (algebraMap B L)).codRestrict (regular l) h.all
  let ι := (regular l).val.toRingHom
  refine SigmaLaurel.recover (B:=B) (ν:=ν) (S:=S) K ?_ ?_ h.diff
    (fun b => Submodule.subset_span ⟨b,rfl⟩) (fun z k g => h.lower k g) ?_ ?_
    ψ ι j (fun _ _ e => Subtype.ext e) (fun _ => rfl)
    (fun x y => h.constants_in _ (units x y)) ?_ n p q w m
  · change 1< value V (j (algebraMap (Polynomial (baseField l)) L X))
    rw [h.evaluate]
    exact SigmaChestnut.grows h.dir.seed
  · intro t g
    change value V (j (algebraMap (Polynomial (baseField l)) L (C t)))=1
    rw [h.eval,aeval_C]
    exact SigmaChestnut.constant (l:=l) t.property ((map_ne_zero_iff _ (algebraMap (baseField l) (U u)).injective).mpr g)
  · intro t
    apply j.injective
    rw [h.eval,aeval_C,h.constants]
    rfl
  · intro b k
    obtain ⟨t,e⟩ := show ∃ t : (baseField l),t.val=j (algebraMap B L b) from
      ⟨⟨_,SigmaChestnut.detect (l:=l) (h.bounded _) (h.all b) k⟩,rfl⟩
    exact ⟨t,j.injective ((h.constants t).trans e)⟩
  apply Subtype.ext
  change j (algebraMap B L (algebraMap (Polynomial (baseField l)) B X))=r.val*z₀.val^2
  rw [←IsScalarTower.algebraMap_apply (Polynomial (baseField l)) B L,h.evaluate,v]

#print axioms Curve.recover
end
end SigmaPoplar

/-! Use the actual integral closure in the finite separable function field. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
variable {L : Type} [Field L] [Algebra ℚ L] {j : L →+* U u}
variable {r z₀ e f : regular l}
variable [Algebra (baseField l) L] [Algebra (Polynomial (baseField l)) L]
variable {D : Derivation ℚ L L}

theorem Curve.normalize (K : Type) [Field K] [Algebra (Polynomial (baseField l)) K] [Algebra K L]
    [IsScalarTower (Polynomial (baseField l)) K L] [IsFractionRing (Polynomial (baseField l)) K]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [CharZero K]
    (h : Curve l a P j D)
    (v : N u a=r.val*z₀.val^2) (n : z₀≠0)
    (p : IsCoprime r (e*f)) (q : z₀∣e*f) (w : IsCoprime e f)
    (m : ∃ y : L,j y*f.val=e.val) : r.val∈j.range := by
  let A := Polynomial (baseField l)
  let B := integralClosure A L
  have : Module.IsTorsionFree A L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective,IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have := IsIntegralClosure.module_free A K L B
  have := IsIntegralClosure.finite A K L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have := integralClosure.isDedekindDomain A K L
  let _ : Algebra (baseField l) B := ((algebraMap A B).comp C).toAlgebra
  let _ : Algebra ℚ B := Algebra.compHom B (algebraMap ℚ (baseField l))
  have : IsScalarTower (baseField l) B L := by
    apply IsScalarTower.of_algebraMap_eq
    intro t
    change algebraMap (baseField l) L t=algebraMap B L (algebraMap A B (C t))
    rw [←IsScalarTower.algebraMap_apply A B L]
    apply j.injective
    rw [h.constants,h.eval,aeval_C]
    rfl
  exact h.recover (B:=B) K v n p q w m

#print axioms Curve.normalize
end
end SigmaPoplar

/-! Differentiate on the rational field generated by the broad argument. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
open IntermediateField
variable {K E : IntermediateField ℚ (U u)} {r z₀ e f : regular l}

abbrev axis (l : Tendsto V u atTop) (a : ℕ → ℕ) :=
  (baseField l).adjoinSet {N u a}

lemma axis_mem (l : Tendsto V u atTop) (a : ℕ → ℕ) : N u a∈axis l a :=
  subset_adjoinSet (baseField l) _ (Set.mem_singleton _)

lemma axis_lower (l : Tendsto V u atTop) (a : ℕ → ℕ) :
    baseField l≤ axis l a := le_adjoinSet _ _

lemma axis_le (l : Tendsto V u atTop) (a : ℕ → ℕ) :
    (axis l a).acl≤ base l a := by
  apply acl_mono
  rw [axis,adjoinSet,restrictScalars_adjoin,adjoinSet,restrictScalars_adjoin]
  exact adjoin.mono ℚ _ _ (Set.union_subset_union_left _ (show
    (baseField l:Set (U u))⊆SigmaTables.constantField l from SigmaTables.initial l))

lemma closed (h : Direction l a P) : ∀ y∈axis l a,P y∈axis l a := by
  have v : axis l a=adjoin ℚ ((baseField l:Set (U u)) ∪ {N u a}) := by
    rw [axis,adjoinSet,restrictScalars_adjoin]
  intro y
  rw [v]
  apply SigmaSharp.adjoin_values le_rfl
  rintro x (p|rfl)
  · rw [h.fix _ (SigmaTables.initial l p)];exact zero_mem _
  rw [h.unit];exact one_mem _

#print axioms axis
#print axioms axis_mem
#print axioms axis_lower
#print axioms axis_le
#print axioms closed
end
end SigmaPoplar

/-! Every embedded algebraic intermediate field above the rational parameter is stable under the derivation. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
open IntermediateField
variable {K E : IntermediateField ℚ (U u)} {r z₀ e f : regular l}

lemma preserves (h : Direction l a P) (m : axis l a≤ E) (e : E≤(axis l a).acl)
    (x : E) : P x.val∈E :=
  SigmaSharp.preserve m (fun y p => m (closed h y p)) x.property (mem_acl.mp (e x.property))

def restrict (P : Derivation ℚ (U u) (U u)) (h : ∀ x : E,P x.val∈E) :
    Derivation ℚ E E where
  toLinearMap :=
    { toFun := fun x => ⟨P x.val,h x⟩
      map_add' := by
        intro x y
        exact Subtype.ext (map_add P x.val y.val)
      map_smul' := by
        intro c x
        apply Subtype.ext
        exact map_smul P.toLinearMap c x.val }
  map_one_eq_zero' := Subtype.ext P.map_one_eq_zero
  leibniz' := fun x y => Subtype.ext (P.leibniz x.val y.val)

lemma restrict_apply (h : ∀ x : E,P x.val∈E) (t : E) :
    (restrict P h t).val=P t.val := rfl

#print axioms preserves
#print axioms restrict
#print axioms restrict_apply
end
end SigmaPoplar

/-! The rational subfield is a genuine fraction field of the polynomial ring at the sampled parameter. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
open IntermediateField
variable {K E : IntermediateField ℚ (U u)} {r z₀ e f : regular l}

def point (l : Tendsto V u atTop) (a : ℕ → ℕ) : Polynomial (baseField l) →+* axis l a :=
  (aeval (R:=baseField l) (N u a)).toRingHom.codRestrict (axis l a) (fun g =>
    SigmaSharp.evaluate_mem (axis_lower l a) (axis_mem l a) g)

lemma point_apply (g : Polynomial (baseField l)) :
    (point l a g).val=aeval (N u a) g := rfl

lemma independent (h : Stock l a) : Transcendental (baseField l) (N u a) := by
  intro b
  obtain ⟨x,k⟩ := SigmaLookup.base_closed (l:=l) b
  have g : N u a∈Base l := k ▸ x.property
  have t := SigmaChestnut.constant (l:=l) g (SigmaChestnut.nonzero h)
  exact (SigmaChestnut.grows h).ne t.symm

lemma field (h : Stock l a) :
    let _ := (point l a).toAlgebra
    IsFractionRing (Polynomial (baseField l)) (axis l a) := by
  let _ := (point l a).toAlgebra
  have : FaithfulSMul (Polynomial (baseField l)) (axis l a) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro f g t
    apply (transcendental_iff_injective.mp (independent h))
    exact congrArg Subtype.val t
  apply IsFractionRing.of_field
  intro z
  obtain ⟨p,q,w⟩ := (mem_adjoin_simple_iff (baseField l) z.val).mp
    (show z.val∈adjoin (baseField l) {N u a} from z.property)
  refine ⟨p,q,Subtype.ext ?_⟩
  exact w

#print axioms point
#print axioms point_apply
#print axioms independent
#print axioms field
end
end SigmaPoplar

/-! All hypotheses of the trace calculation now follow within a finite extension of the argument field. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
open IntermediateField
variable {K E : IntermediateField ℚ (U u)} {r z₀ e f : regular l}

theorem descend [Algebra (axis l a) E] [FiniteDimensional (axis l a) E]
    (s : Stock l a) (b : axis l a≤ E) (i : E≤(axis l a).acl)
    (k : ∀ t : axis l a,(algebraMap (axis l a) E t).val=t.val)
    (v : N u a=r.val*z₀.val^2) (n : z₀≠0)
    (p : IsCoprime r (e*f)) (q : z₀∣e*f) (w : IsCoprime e f)
    (m : ∃ y∈E,y*f.val=e.val) : r.val∈E := by
  obtain ⟨P,h⟩ := SigmaWalnut.direction_exists s
  let D := restrict P (preserves h b i)
  let _ := (point l a).toAlgebra
  have := field s
  let _ := Algebra.compHom E (point l a)
  let _ := (inclusion ((axis_lower l a).trans b)).toRingHom.toAlgebra
  have : IsScalarTower (Polynomial (baseField l)) (axis l a) E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have g : Curve l a P E.val.toRingHom D := by
    refine ⟨h,fun x => axis_le l a (i x.property),fun _ => rfl,?_,fun _ => rfl⟩
    intro t
    exact k (point l a t)
  obtain ⟨x,y,o⟩ := m
  obtain ⟨t,d⟩ := g.normalize (axis l a) v n p q w ⟨⟨x,y⟩,o⟩
  exact d ▸ t.property

#print axioms descend
end
end SigmaPoplar

/-! A coprime ratio supported on the square factor recovers the complementary factor over the small field. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
open IntermediateField
variable {K E : IntermediateField ℚ (U u)} {r z₀ e f : regular l}

theorem separate (s : Stock l a) (v : N u a=r.val*z₀.val^2) (n : z₀≠0)
    (p : IsCoprime r (e*f)) (q : z₀∣e*f) (w : IsCoprime e f)
    (m : x*f.val=e.val) (h : x∈(axis l a).acl) :
    r.val∈(axis l a).adjoinSet {x} := by
  let K := axis l a
  let E := K.adjoinSet {x}
  have b : K≤ E := le_adjoinSet K _
  have i : E≤ K.acl :=
    adjoinSet_le_iff.mpr ⟨le_acl _,Set.singleton_subset_iff.mpr h⟩
  let _ := (inclusion b).toRingHom.toAlgebra
  have : FiniteDimensional K E := adjoin.finiteDimensional (mem_acl.mp h).isIntegral
  exact descend (E:=E) s b i (fun _ => rfl) v n p q w ⟨x,subset_adjoinSet K _ rfl,m⟩

#print axioms separate
end
end SigmaPoplar

/-! Pointwise coprimality lifts to a Bezout identity in the ring of regular sequences. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
open IntermediateField
variable {K E : IntermediateField ℚ (U u)} {r z₀ e f : regular l}
variable {A Q R : ℕ → ℕ} {m n : ℤ}

def nat (l : Tendsto V u atTop) (Q : ℕ → ℕ) : regular l :=
  ⟨N u Q,SigmaDenominators.nat_mem l Q⟩

def int (l : Tendsto V u atTop) (w : ℕ → ℤ) : regular l :=
  ⟨_,SigmaDenominators.int_mem l w⟩

lemma coprime (l : Tendsto V u atTop) (w : ∀ᶠ i in u,(Q i).Coprime (R i)) :
    IsCoprime (nat l Q) (nat l R) := by
  let g := fun i => Nat.gcdA (Q i) (R i)
  let h := fun i => Nat.gcdB (Q i) (R i)
  refine ⟨int l g,int l h,Subtype.ext ?_⟩
  change liftQ u (fun i => (g i:ℚ))*N u Q+liftQ u (fun i => (h i:ℚ))*N u R=1
  rw [N,N,←map_mul,←map_mul,←map_add,←map_one (liftQ u)]
  apply mk_eq_mk.mpr
  filter_upwards [w] with i t
  change (g i:ℚ)*Q i+(h i:ℚ)*R i=1
  have k := Nat.gcd_eq_gcd_ab (Q i) (R i)
  rw [t.gcd_eq_one,Int.natCast_one] at k
  unfold g h
  rw [mul_comm,mul_comm (↑(Nat.gcdB _ _):ℚ)]
  exact_mod_cast k.symm

#print axioms nat
#print axioms int
#print axioms coprime
end
end SigmaPoplar

/-! Split any nonzero integer power into two coprime regular factors. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
open IntermediateField
variable {K E : IntermediateField ℚ (U u)} {r z₀ e f : regular l}
variable {A Q R : ℕ → ℕ} {m n : ℤ}

lemma signed (r : regular l) (p : r.val≠0) (o : m≠0) :
    IsCoprime (r^m.toNat) (r^(-m).toNat) ∧
      r∣r^m.toNat*r^(-m).toNat ∧
      r.val^m*(r^(-m).toNat).val=(r^m.toNat).val := by
  have a : r.val^m*(r^(-m).toNat).val=(r^m.toNat).val := by
    have c := zpow_natCast_sub_natCast₀ p m.toNat (-m).toNat
    rw [show (m.toNat:ℤ)-(-m).toNat=m by omega] at c
    exact (eq_div_iff (pow_ne_zero _ p)).mp c
  refine ⟨?_,?_,a⟩
  · rcases lt_or_gt_of_ne o with b|b
    · rw [show m.toNat=0 by omega,pow_zero]
      exact isCoprime_one_left
    rw [show (-m).toNat=0 by omega,pow_zero]
    exact isCoprime_one_right
  rw [←pow_add]
  exact dvd_pow_self _ (by omega)

lemma other {a b : regular l} (p : IsCoprime a b) (i j : ℕ) : IsCoprime (a^i) (b^j) :=
  p.pow_left.pow_right

#print axioms signed
#print axioms other
end
end SigmaPoplar

/-! Any algebraic ratio supported at both bases recovers the remaining factor. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
open IntermediateField
variable {K E : IntermediateField ℚ (U u)} {r z₀ e f : regular l}
variable {A Q R : ℕ → ℕ} {m n : ℤ}

lemma ratio {b c : regular l} (s : Stock l a)
    (v : N u a=r.val*(b.val*c.val)^2) (u₁ : b.val≠0) (u₂ : c.val≠0)
    (i : IsCoprime r b) (j : IsCoprime r c) (k : IsCoprime b c)
    (p : m≠0) (q : n≠0) (g : b.val^m*c.val^n∈(axis l a).acl) :
    r.val∈(axis l a).adjoinSet {b.val^m*c.val^n} := by
  obtain ⟨d,o,w⟩ := signed b u₁ p
  obtain ⟨e,t,y⟩ := signed c u₂ q
  let h := b^m.toNat*c^n.toNat
  let f := b^(-m).toNat*c^(-n).toNat
  have u : IsCoprime h f :=
    (d.mul_right (other k _ _)).mul_left ((other k.symm _ _).mul_right e)
  refine separate (z₀:=b*c) s v ?_ ?_ ?_ u ?_ g
  · exact fun a => mul_ne_zero u₁ u₂ (congrArg Subtype.val a)
  · exact (i.pow_right.mul_right j.pow_right).mul_right
      (i.pow_right.mul_right j.pow_right)
  · unfold h f
    rw [mul_mul_mul_comm]
    exact mul_dvd_mul o t
  change b.val^m*c.val^n*((b^(-m).toNat).val*(c^(-n).toNat).val)=
    (b^m.toNat).val*(c^n.toNat).val
  rw [mul_mul_mul_comm,w,y]

#print axioms ratio
end
end SigmaPoplar

/-! Algebraicity of a signed monomial in the two square bases implies algebraicity of the complementary factor. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
open IntermediateField
variable {K E : IntermediateField ℚ (U u)} {r z₀ e f : regular l}
variable {A Q R : ℕ → ℕ} {m n : ℤ}

theorem support (s : Stock l a) (v : N u a=N u A*(N u Q*N u R)^2)
    (i : ∀ᶠ t in u,(A t).Coprime (Q t)) (j : ∀ᶠ t in u,(A t).Coprime (R t))
    (k : ∀ᶠ t in u,(Q t).Coprime (R t)) (p : m≠0) (q : n≠0)
    (h : N u Q^m*N u R^n∈(axis l a).acl) :
    N u A∈(axis l a).adjoinSet {N u Q^m*N u R^n} := by
  have nz : N u Q*N u R≠0 := by
    intro o
    apply SigmaChestnut.nonzero s
    rw [v,o]
    ring
  exact ratio (r:=nat l A) (b:=nat l Q) (c:=nat l R) s v (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)
    (coprime l i) (coprime l j) (coprime l k) p q h

theorem complementary (s : Stock l a) (v : N u a=N u A*(N u Q*N u R)^2)
    (i : ∀ᶠ t in u,(A t).Coprime (Q t)) (j : ∀ᶠ t in u,(A t).Coprime (R t))
    (k : ∀ᶠ t in u,(Q t).Coprime (R t)) (p : m≠0) (q : n≠0)
    (h : N u Q^m*N u R^n∈(axis l a).acl) :
    N u A∈(axis l a).acl :=
  (adjoinSet_le_iff.mpr ⟨le_acl _,Set.singleton_subset_iff.mpr h⟩)
    (support s v i j k p q h)

#print axioms support
#print axioms complementary
end
end SigmaPoplar

/-! No nonconstant signed monomial can lie in the argument closure when all three factors lie outside. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
open IntermediateField
variable {K E : IntermediateField ℚ (U u)} {r z₀ e f : regular l}
variable {A Q R : ℕ → ℕ} {m n : ℤ}

lemma unroot {w : U u} (h : w^m∈E.acl) (p : m≠0) : w∈E.acl := by
  apply mem_acl.mpr
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast] at h
    exact (IsIntegral.of_pow (n:=n) (Nat.pos_of_ne_zero fun e => p (by rw [e];rfl)) (mem_acl.mp h).isIntegral).isAlgebraic
  | negSucc n =>
    rw [zpow_negSucc] at h
    exact (IsIntegral.of_pow (n:=n+1) (Nat.succ_pos _) (mem_acl.mp (inv_mem_iff.mp h)).isIntegral).isAlgebraic

theorem exclude (s : Stock l a) (v : N u a=N u A*(N u Q*N u R)^2)
    (i : ∀ᶠ t in u,(A t).Coprime (Q t)) (j : ∀ᶠ t in u,(A t).Coprime (R t))
    (k : ∀ᶠ t in u,(Q t).Coprime (R t))
    (d : N u A∉(axis l a).acl) (b : N u Q∉(axis l a).acl) (c : N u R∉(axis l a).acl)
    (p : m≠0 ∨ n≠0) : N u Q^m*N u R^n∉(axis l a).acl := by
  intro h
  by_cases t : m=0
  · rw [t,zpow_zero,one_mul] at h
    exact c (unroot h (p.resolve_left (not_not.mpr t)))
  by_cases w : n=0
  · rw [w,zpow_zero,mul_one] at h
    exact b (unroot h t)
  exact d (complementary s v i j k t w h)

#print axioms unroot
#print axioms exclude
end
end SigmaPoplar

/-! At a sampled starting value, every divisor in the prime band lies outside the argument closure. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
open IntermediateField
variable {K E : IntermediateField ℚ (U u)} {r z₀ e f : regular l}
variable {A Q R : ℕ → ℕ} {m n : ℤ}
open SigmaSail (Sample)
open SigmaBay (origin InBand)
variable {H k x₀ p : ℕ → ℕ}

lemma unlisted (s : Sample u x₀ V H k p) (miss : ∀ i,¬Squarefree (x₀ i))
    (band : ∀ᶠ i in u,InBand V H k Q x₀ p i) :
    N u Q∉(axis s.top (origin x₀ p)).acl := by
  intro h
  have n : N u Q∉(baseField s.top).acl := by
    intro y
    obtain ⟨z,f⟩ := SigmaLookup.base_closed (l:=s.top) (mem_acl.mp y)
    have g : N u Q∈Base s.top := by rw [←f]; exact z.property
    apply (SigmaDenominators.large s.top (band.mono fun _ t => t.1.le)).2
    exact (regular s.top).algebraMap_mem ⟨_,inv_mem g⟩
  apply SigmaBay.independent s miss band
  apply axis_le s.top Q
  change N u (origin x₀ p)∈SigmaQuota.line (baseField s.top) (N u Q)
  rw [SigmaQuota.exchange (x:=N u (origin x₀ p)) h n]
  exact SigmaQuota.enters _ _

#print axioms unlisted
end
end SigmaPoplar

/-! The original sampled argument has the size and breadth required for the curve calculation. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
open IntermediateField
variable {K E : IntermediateField ℚ (U u)} {r z₀ e f : regular l}
variable {A Q R : ℕ → ℕ} {m n : ℤ}
open SigmaSail (Sample)
open SigmaBay (origin InBand)
variable {H k x₀ p : ℕ → ℕ}

lemma large_sample (s : Sample u x₀ V H k p) : Stock s.top (origin x₀ p) := by
  have g : ∀ᶠ i in u,V i≤ origin x₀ p i ∧ origin x₀ p i< V i^6 := by
    filter_upwards [s.runs,s.tight.eventually (eventually_gt_atTop 80),
      s.long.eventually (eventually_gt_atTop 1)] with i r d h
    obtain ⟨a,q,t,_,hq,ht,_,_,_,_,_,_,l,b,_,f,_,y,v⟩ := r.triple
    unfold origin
    rw [v]
    constructor
    · exact l.le.trans (Nat.le_mul_of_pos_right _ (pow_pos (mul_pos hq.pos ht.pos) _))
    let C := H i^(k i+16)
    have m : a*(q*t)^2≤ C*(C*C)^2 :=
      Nat.mul_le_mul b.le (Nat.pow_le_pow_left (Nat.mul_le_mul f.le y.le) _)
    apply m.trans_lt
    rw [show C*(C*C)^2=C^5 by ring,s.scale i,←pow_mul]
    rw [←pow_mul]
    exact Nat.pow_lt_pow_right h (by omega)
  exact ⟨g.mono fun _ t => t.1,g.mono fun _ t => t.2,
    s.wide ((SigmaRange.const s.top 0).small s.top)⟩

#print axioms large_sample
end
end SigmaPoplar

/-! A sample starts at a split into three distinct primes in the required interval. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
open IntermediateField
variable {K E : IntermediateField ℚ (U u)} {r z₀ e f : regular l}
variable {A Q R : ℕ → ℕ} {m n : ℤ}
open SigmaSail (Sample)
open SigmaBay (origin InBand)
variable {H k x₀ p : ℕ → ℕ}

structure Split (M B X A Q R : ℕ) : Prop where
  pa : A.Prime
  pq : Q.Prime
  pr : R.Prime
  aq : A≠Q
  ar : A≠R
  qr : Q≠R
  ha : M< A ∧ A≤ B
  hq : M< Q ∧ Q≤ B
  hr : M< R ∧ R≤ B
  v : X=A*(Q*R)^2

def At (u : Ultrafilter ℕ) (x₀ V H k p A Q R : ℕ → ℕ) : Prop :=
  ∀ᶠ i in u,Split (V i) (H i^(k i+16)) (x₀ (p i)) (A i) (Q i) (R i)

lemma split (s : Sample u x₀ V H k p) : ∃ A Q R,At u x₀ V H k p A Q R := by
  have t : ∀ᶠ i in u,∃ a q r,Split (V i) (H i^(k i+16)) (x₀ (p i)) a q r := by
    filter_upwards [s.runs] with i e
    obtain ⟨a,q,r,w,y,z,i,j,l,_,_,_,a₁,a₂,q₁,q₂,r₁,r₂,v⟩ := e.triple
    exact ⟨a,q,r,w,y,z,i,j,l,⟨a₁,a₂.le⟩,⟨q₁,q₂.le⟩,⟨r₁,r₂.le⟩,v⟩
  choose! A Q R g using fun i
    (w : ∃ a q r,Split (V i) (H i^(k i+16)) (x₀ (p i)) a q r) => w
  exact ⟨A,Q,R,t.mono fun i h => g i h⟩

lemma At.eq (t : At u x₀ V H k p A Q R) :
    N u (origin x₀ p)=N u A*(N u Q*N u R)^2 := by
  rw [sq,←N_mul,←N_mul,←N_mul]
  apply N_eq
  filter_upwards [t] with i e
  simpa only [sq,origin] using e.v

#print axioms Split
#print axioms At
#print axioms split
#print axioms At.eq
end
end SigmaPoplar

/-! At a sampled starting triple every nonconstant signed monomial in the two squared primes is transcendental over the argument. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
open IntermediateField
variable {K E : IntermediateField ℚ (U u)} {r z₀ e f : regular l}
variable {A Q R : ℕ → ℕ} {m n : ℤ}
open SigmaSail (Sample)
open SigmaBay (origin InBand)
variable {H k x₀ p : ℕ → ℕ}

theorem obstruction (s : Sample u x₀ V H k p) (miss : ∀ i,¬Squarefree (x₀ i))
    (t : At u x₀ V H k p A Q R) (d : m≠0 ∨ n≠0) :
    Transcendental (axis s.top (origin x₀ p)) (N u Q^m*N u R^n) := by
  intro v
  refine exclude (large_sample s) t.eq ?_ ?_ ?_ (unlisted s miss ?_)
    (unlisted s miss ?_) (unlisted s miss ?_) d (mem_acl.mpr v)
  · exact t.mono fun _ e => (Nat.coprime_primes e.pa e.pq).mpr e.aq
  · exact t.mono fun _ e => (Nat.coprime_primes e.pa e.pr).mpr e.ar
  · exact t.mono fun _ e => (Nat.coprime_primes e.pq e.pr).mpr e.qr
  · filter_upwards [t] with i e
    exact ⟨e.ha.1,e.ha.2,by rw [e.v];exact dvd_mul_right ..⟩
  · filter_upwards [t] with i e
    refine ⟨e.hq.1,e.hq.2,?_⟩
    rw [e.v]
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right ..) (by decide : 2≠0)) _
  filter_upwards [t] with i e
  refine ⟨e.hr.1,e.hr.2,?_⟩
  rw [e.v]
  exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_left ..) (by decide : 2≠0)) _

#print axioms obstruction
end
end SigmaPoplar

/-! The only signed monomials algebraic over the argument are its integral powers. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
open IntermediateField
variable {K E : IntermediateField ℚ (U u)} {r z₀ e f : regular l}
variable {A Q R : ℕ → ℕ} {m n : ℤ}
open SigmaSail (Sample)
open SigmaBay (origin InBand)
variable {H k x₀ p : ℕ → ℕ}

lemma adjust {A Q R X : U u} (u₀ : X≠0) (e : X=A*(Q*R)^2) (d m n : ℤ) :
    A^d*Q^m*R^n/X^d=Q^(m-2*d)*R^(n-2*d) := by
  have t : Q*R≠0 := fun w => u₀ (by rw [e,w];ring)
  rw [zpow_sub₀ (left_ne_zero_of_mul t),zpow_sub₀ (right_ne_zero_of_mul t),div_mul_div_comm,
    ←mul_zpow,div_eq_div_iff (zpow_ne_zero _ u₀) (zpow_ne_zero _ t),e,mul_zpow A,
    zpow_mul,zpow_two,←sq]
  ring

theorem weights (s : Sample u x₀ V H k p) (miss : ∀ i,¬Squarefree (x₀ i))
    (t : At u x₀ V H k p A Q R) (d m n : ℤ) :
    N u A^d*N u Q^m*N u R^n∈(axis s.top (origin x₀ p)).acl ↔ m=2*d ∧ n=2*d := by
  have a := axis_mem s.top (origin x₀ p)
  have b := le_acl _ (zpow_mem a d)
  constructor
  · intro e
    have w := div_mem e b
    rw [adjust (SigmaChestnut.nonzero (large_sample s)) t.eq] at w
    by_contra! v
    have f : m-2*d≠0 ∨ n-2*d≠0 := by omega
    exact obstruction s miss t f (mem_acl.mp w)
  rintro ⟨rfl,rfl⟩
  rw [mul_assoc,←mul_zpow, zpow_mul,zpow_two,←sq,←mul_zpow,←t.eq]
  exact b

#print axioms adjust
#print axioms weights
end
end SigmaPoplar

/-! Arbitrarily large returns at every exponent above five require the exact monomial classification. -/

namespace SigmaPoplar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog
open scoped Classical NNReal Topology
open SigmaVojta SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log exp)
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq split_height)
open SigmaDenominators (regular mem_regular)
open SigmaWalnut (Stock Priced Direction toll)
open SigmaVolumeTest (away)
open SigmaChestnut (value valuation)
open Polynomial
open SigmaBracketBound (baseField)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {V a : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x y z : U u} {t : ℝ}
variable {P : Derivation ℚ (U u) (U u)}
open IntermediateField
variable {K E : IntermediateField ℚ (U u)} {r z₀ e f : regular l}
variable {A Q R : ℕ → ℕ} {m n : ℤ}
open SigmaSail (Sample)
open SigmaBay (origin InBand)
variable {H k x₀ p : ℕ → ℕ}

theorem necessary (c : SigmaVojta.Orbit.Chain x₀) (miss : ∀ i,¬Squarefree (x₀ i))
    (r : SigmaSail.Returns x₀) :
    ∃ (u : Ultrafilter ℕ) (V H k p A Q R : ℕ → ℕ) (s : Sample u x₀ V H k p),
      At u x₀ V H k p A Q R ∧
      ∀ d m n : ℤ,
        IsAlgebraic (axis s.top (origin x₀ p)) (N u A^d*N u Q^m*N u R^n) ↔
          m=2*d ∧ n=2*d := by
  obtain ⟨u,V,H,k,p,s⟩ := SigmaSail.sample c r
  obtain ⟨A,Q,R,t⟩ := split s
  exact ⟨u,V,H,k,p,A,Q,R,s,t,fun d m n => mem_acl.symm.trans (weights s miss t d m n)⟩

#print axioms necessary
end
end SigmaPoplar
