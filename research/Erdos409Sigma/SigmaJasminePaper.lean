import SigmaAzaleaPaper

/-! Every fresh balanced split on the fifth-power samples costs a uniform positive amount. -/

/-! The valuation order cannot reach a bound strictly above the normalized height. -/

namespace SigmaJasmine
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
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
variable {x z w s : U u} {H F : Subfield (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaLookup (Base)
open SigmaEcho (localRing Short band price Operates Motion)
open SigmaContact (Flow ShortOrder)
variable {K : Subring (U u)} {k : ℕ}

lemma avoid (l : Tendsto M u atTop) (p : ∀ᶠ i in u,(y i).Prime)
    (b : ∀ᶠ i in u,M i≤ y i) (n : x≠0)
    (h : ∀ᶠ i in u,height (x.rep i) < (k:ℝ)*rate M i) : x/N u y^k∉place u y := by
  intro t
  have a := price p n k t
  obtain ⟨i,e,g,hp,m,w⟩ := (a.and (h.and (b.and
    ((l.eventually (eventually_gt_atTop 0)).and (away n))))).exists
  have j : rate M i≤ rate y i :=
    Real.log_le_log (by exact_mod_cast m) (by exact_mod_cast hp)
  have f : log (x.rep i).num.natAbs ≤ height (x.rep i) := by
    rw [SigmaLookup.height_log]
    exact Real.log_le_log (by exact_mod_cast Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr w))
      (by exact_mod_cast le_max_left ..)
  exact g.not_ge ((mul_le_mul_of_nonneg_left j (Nat.cast_nonneg k)).trans (e.trans f))

lemma order (l : Tendsto M u atTop) (p : ∀ᶠ i in u,(y i).Prime)
    (b : ∀ᶠ i in u,M i≤ y i) (s : K≤ place u y) {X t : K} (n : X≠0)
    (h : ∀ᶠ i in u,height (X.val.rep i) < (k:ℝ)*rate M i)
    (v : Vanishes u y t.val) : ¬t^k∣X := by
  rintro ⟨r,e⟩
  apply avoid l p b (fun g => n (Subtype.ext g)) h
  rw [e,Subring.coe_mul,Subring.coe_pow,mul_div_right_comm,←div_pow]
  exact mul_mem (pow_mem v _) (s r.property)

#print axioms avoid
#print axioms order
end
end SigmaJasmine

/-! Finite height implies finite order at every moving prime of the given size. -/

namespace SigmaJasmine
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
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
variable {x z w s : U u} {H F : Subfield (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaLookup (Base)
open SigmaEcho (localRing Short band price Operates Motion)
open SigmaContact (Flow ShortOrder)
variable {K : Subring (U u)} {k : ℕ}

lemma finite (l : Tendsto M u atTop) (p : ∀ᶠ i in u,(y i).Prime)
    (b : ∀ᶠ i in u,M i≤ y i) (s : K≤ place u y) {X t : K} (n : X≠0)
    (h : X.val∈small (rate_top l)) (v : Vanishes u y t.val) : ∃ k : ℕ, ¬t^k∣X := by
  obtain ⟨C,g⟩ := mem_bddHeight.mp h
  obtain ⟨k,j⟩ := exists_nat_gt C
  refine ⟨k,order l p b s n ?_ v⟩
  filter_upwards [g,(rate_top l).eventually (eventually_gt_atTop 0)] with i a r
  exact a.trans_lt (mul_lt_mul_of_pos_right j r)

lemma rect_bound (l : Tendsto M u atTop) (p : ∀ᶠ i in u,(y i).Prime)
    (b : ∀ᶠ i in u,M i≤ y i) (s : K≤ place u y) {X t : K} (n : X≠0)
    (h : Short l (7*k) X.val) (v : Vanishes u y t.val) : ¬t^(7*k+1)∣X := by
  refine order l p b s n ?_ v
  filter_upwards [h.height (1/2) (by norm_num),
    (rate_top l).eventually (eventually_gt_atTop 0)] with i a r
  push_cast
  linarith only [a,r]

#print axioms finite
#print axioms rect_bound
end
end SigmaJasmine

/-! Transversality in a moving subfield bounds the orders of all its small nonzero elements. -/

namespace SigmaJasmine
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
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
variable {x z w s : U u} {H F : Subfield (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaLookup (Base)
open SigmaEcho (localRing Short band price Operates Motion)
open SigmaContact (Flow ShortOrder)
variable {K : Subring (U u)} {k : ℕ}
open SigmaEcho (divide generator)
variable {R : Type} [Field R] [Algebra F R] [CharZero R]
variable [Algebra F (localRing H y)]
variable {φ : localRing H y →ₐ[F] R} {V : localRing H y →+ localRing H y}
variable {A Q P X : localRing H y}

structure Site (l : Tendsto M u atTop) (φ : localRing H y →ₐ[F] R)
    (V : localRing H y →+ localRing H y) : Prop where
  prime : ∀ᶠ i in u,(y i).Prime
  above : ∀ᶠ i in u,M i≤ y i
  coeff : F≤ Base l
  scalars : ∀ c : F,(algebraMap F (localRing H y) c).val=c.val
  ker : ∀ v, φ v=0 ↔ Vanishes u y v.val
  flow : Flow F V
  move : ∃ t,φ t=0 ∧ φ (V t)≠0

omit [CharZero R] in
lemma Site.gen (g : Site l φ V) {t : localRing H y} (m : φ (V t)≠0) :
    ∀ x, φ x=0 → t∣x :=
  fun _ => generator g.flow (SigmaEcho.chain g.prime)
    (fun v a => SigmaEcho.unit g.prime v (mt (g.ker v).mpr a)) m

lemma Site.survive (g : Site l φ V) (i : X.val∈small (rate_top l)) (n : X≠0)
    (e : V X=0) : ¬Vanishes u y X.val := by
  obtain ⟨t,d,v⟩ := g.move
  obtain ⟨k,j⟩ := finite l g.prime g.above inf_le_right n i ((g.ker t).mp d)
  obtain ⟨m,_,a,h,r⟩ := divide (g.gen v) k j
  exact mt (g.ker X).mpr (SigmaSycamore.unit g.flow d v e ⟨m,a,h,r⟩)

#print axioms Site.gen
#print axioms Site.survive
end
end SigmaJasmine

/-! Height of a polynomial of bidegree at most d in the primary product and one prime. -/

namespace SigmaJasmine
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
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
variable {x z w s : U u} {H F : Subfield (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaLookup (Base)
open SigmaEcho (localRing Short band price Operates Motion)
open SigmaContact (Flow ShortOrder)
variable {K : Subring (U u)} {k : ℕ}

lemma primary (l : Tendsto M u atTop) (ga : band u M a) (gq : band u M q) (gr : band u M r) :
    Short l (5*(1001/1000)) (source (N u a) (N u q) (N u r)) := by
  apply Short.mono ((ga.short l).mul (((gq.short l).mul (gr.short l)).pow 2))
  norm_num

open SigmaSycamore in
lemma rectangle [Algebra F K] {X Q t : K}
    (v : F≤ Base l) (e : ∀ c : F,(algebraMap F K c).val=c.val)
    (i : Short l (5*(1001/1000)) X.val) (j : Short l (1001/1000) Q.val)
    (h : t ∈ rect F X Q k) : Short l (7*k) t.val := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b,rfl⟩ := hx
    simp only [pairPowers,Subring.coe_mul,Subring.coe_pow]
    apply Short.mono ((i.pow _).mul (j.pow _))
    have a : (b.1.val:ℝ) ≤ k := by exact_mod_cast (show b.1.val≤ k by omega)
    have d : (b.2.val:ℝ) ≤ k := by exact_mod_cast (show b.2.val≤ k by omega)
    linarith only [a,d,Nat.cast_nonneg (α:=ℝ) k]
  | zero => exact (SigmaEcho.constant (zero_mem (Base l))).mono (by positivity)
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx =>
    rw [Algebra.smul_def,Subring.coe_mul,e]
    simpa only [zero_add] using (SigmaEcho.constant (v c.property)).mul hx

#print axioms primary
#print axioms rectangle
end
end SigmaJasmine

/-! Apply the dimension comparison at the moving prime to the two small primary coordinates. -/

namespace SigmaJasmine
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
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
variable {x z w s : U u} {H F : Subfield (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaLookup (Base)
open SigmaEcho (localRing Short band price Operates Motion)
open SigmaContact (Flow ShortOrder)
variable {K : Subring (U u)} {k : ℕ}
open SigmaEcho (divide generator)
variable {R : Type} [Field R] [Algebra F R] [CharZero R]
variable [Algebra F (localRing H y)]
variable {φ : localRing H y →ₐ[F] R} {V : localRing H y →+ localRing H y}
variable {A Q P X : localRing H y}
open SigmaSycamore (rect pair survival)

lemma Site.trans (g : Site l φ V)
    (i : Short l (5*(1001/1000)) X.val) (j : Short l (1001/1000) Q.val)
    (h : AlgebraicIndependent F (pair X.val Q.val)) (p : V X=0) (d : V Q=Q) :
    Transcendental F (φ X) ∨ Transcendental F (φ Q) := by
  let f : localRing H y →ₐ[F] U u :=
    { (localRing H y).subtype with commutes' := g.scalars }
  have a : AlgebraicIndependent F (pair X Q) := by
    apply AlgebraicIndependent.of_comp f
    have b : f ∘ pair X Q=pair X.val Q.val := by funext k;cases k <;> rfl
    rwa [b]
  obtain ⟨t,b,c⟩ := g.move
  apply survival a g.flow p d b c
  intro k Y m n
  exact divide (g.gen c) (7*k+1) (rect_bound l g.prime g.above inf_le_right n
    (rectangle g.coeff g.scalars i j m) ((g.ker t).mp b))

#print axioms Site.trans
end
end SigmaJasmine

/-! Any small subfield of constants in the moving field is integral at this prime. -/

namespace SigmaJasmine
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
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
variable {x z w s : U u} {H F : Subfield (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaLookup (Base)
open SigmaEcho (localRing Short band price Operates Motion)
open SigmaContact (Flow ShortOrder)
variable {K : Subring (U u)} {k : ℕ}
open SigmaEcho (divide generator)
variable {R : Type} [Field R] [Algebra F R] [CharZero R]
variable [Algebra F (localRing H y)]
variable {φ : localRing H y →ₐ[F] R} {V : localRing H y →+ localRing H y}
variable {A Q P X : localRing H y}
open SigmaSycamore (rect pair survival)
variable {δ : U u →+ U u} {W : Flow F δ} {S : Set (U u)}
open SigmaMagnolia (ringOf closure)

lemma Site.integral (g : Site l φ V)
    (e : ∀ t : localRing H y,(V t).val=δ t.val)
    {B : Subfield (U u)} (h : B≤ H) (i : B≤ small (rate_top l)) (c : ∀ x∈B,δ x=0)
    {x : U u} (m : x∈B) : x∈place u y := by
  by_contra r
  have p : x≠0 := fun n => r (by rw [n];exact zero_mem _)
  have t := valuation g.prime r
  let a : localRing H y := ⟨x⁻¹,h (inv_mem m),t⟩
  have n : a≠0 := fun z => inv_ne_zero p (congrArg Subtype.val z)
  have w : V a=0 := Subtype.ext ((e a).trans (c _ (inv_mem m)))
  have j := g.survive (X:=a) (i (inv_mem m)) n w
  have k := ((local_unit g.prime t).mp j).2.2
  exact r (by rwa [inv_inv] at k)

lemma Site.constants (g : Site l φ V)
    (e : ∀ t : localRing H y,(V t).val=δ t.val)
    (f : F≤ H) (h : ∀ x∈S,x∈H) (i : ∀ x∈S,x∈small (rate_top l))
    {x : U u} (m : x∈closure W S) : x∈localRing H y := by
  have k : closure W S≤ H := fun _ u => SigmaAzalea.generated f h u.1
  have j : closure W S≤ small (rate_top l) :=
    fun _ u => SigmaAzalea.generated (g.coeff.trans (little_le _)) i u.1
  exact ⟨k m,g.integral e k j (fun _ u => u.2) m⟩

#print axioms Site.integral
#print axioms Site.constants
end
end SigmaJasmine

/-! The shared coordinate algebra embeds into the local ring, with its original scalar action. -/

namespace SigmaJasmine
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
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
variable {x z w s : U u} {H F : Subfield (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaLookup (Base)
open SigmaEcho (localRing Short band price Operates Motion)
open SigmaContact (Flow ShortOrder)
variable {K : Subring (U u)} {k : ℕ}
open SigmaEcho (divide generator)
variable {R : Type} [Field R] [Algebra F R] [CharZero R]
variable [Algebra F (localRing H y)]
variable {φ : localRing H y →ₐ[F] R} {V : localRing H y →+ localRing H y}
variable {A Q P X : localRing H y}
open SigmaSycamore (rect pair survival)
variable {δ : U u →+ U u} {W : Flow F δ} {S : Set (U u)}
open SigmaMagnolia (ringOf closure)

lemma Site.ring (g : Site l φ V) (e : ∀ t : localRing H y,(V t).val=δ t.val)
    (f : F≤ H) (h : ∀ x∈S,x∈localRing H y) (i : ∀ x∈S,x∈small (rate_top l)) :
    (ringOf W S).toSubring ≤ localRing H y := by
  intro x b
  change x ∈ ringOf W S at b
  induction b using Algebra.adjoin_induction with
  | mem z m =>
    rcases m with m|m
    · exact g.constants e f (fun _ j => (h _ j).1) i m
    · exact h z m
  | algebraMap c =>
    exact ⟨f c.property,SigmaEcho.pass l g.prime g.above (g.coeff c.property)⟩
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b

omit [CharZero R] in
def Site.lift (g : Site l φ V) (i : (ringOf W S).toSubring ≤ localRing H y) :
    ringOf W S →ₐ[F] localRing H y where
  toFun t := ⟨t.val,i t.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' c := Subtype.ext (g.scalars c).symm

#print axioms Site.ring
#print axioms Site.lift
end
end SigmaJasmine

/-! Lift the two-coordinate obstruction into the valuation ring of the prime square. -/

namespace SigmaJasmine
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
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
variable {x z w s : U u} {H F : Subfield (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaLookup (Base)
open SigmaEcho (localRing Short band price Operates Motion)
open SigmaContact (Flow ShortOrder)
variable {K : Subring (U u)} {k : ℕ}
open SigmaEcho (divide generator)
variable {R : Type} [Field R] [Algebra F R] [CharZero R]
variable [Algebra F (localRing H y)]
variable {φ : localRing H y →ₐ[F] R} {V : localRing H y →+ localRing H y}
variable {A Q P X : localRing H y}
open SigmaSycamore (rect pair survival)
variable {δ : U u →+ U u} {W : Flow F δ} {S : Set (U u)}
open SigmaMagnolia (ringOf closure)
open SigmaAzalea (InBand)
open SigmaContact (powers)
variable {σ : F}

theorem Site.excluded (g : Site l φ V) (W : Flow F δ)
    (e : ∀ t : localRing H y,(V t).val=δ t.val) (f : F≤ H)
    (a₀ : δ A.val=(-2*(1+σ)) • A.val) (q₀ : δ Q.val=Q.val)
    (s₀ : σ ≠ 0) (r₀ : δ P.val=σ • P.val)
    (i : AlgebraicIndependent F (pair (source A.val Q.val P.val) Q.val))
    (j : ¬LinearIndependent F (powers A.val Q.val P.val 72))
    (b : ∀ z∈({A.val,Q.val,P.val} : Set (U u)),InBand l z)
    (x : Short l (5*(1001/1000)) (source A.val Q.val P.val))
    (q : Short l (1001/1000) Q.val)
    (o : Vanishes u y (output A.val Q.val P.val))
    (d : Vanishes u y (δ (output A.val Q.val P.val)))
    (m : output A.val Q.val P.val ≠ 0) : False := by
  let S : Set (U u) := {A.val,Q.val,P.val}
  have ab : A.val∈S := Or.inl rfl
  have qb : Q.val∈S := Or.inr (Or.inl rfl)
  have pb : P.val∈S := Or.inr (Or.inr rfl)
  have v : ∀ z∈S,z∈localRing H y := by
    rintro z (rfl|rfl|rfl)
    · exact A.property
    · exact Q.property
    · exact P.property
  have z := g.trans (X:=source A Q P) (Q:=Q) x q i
    (Subtype.ext ((e _).trans (SigmaMagnolia.fixed W a₀ q₀ r₀)))
    (Subtype.ext ((e _).trans q₀))
  let J := g.lift (W:=W) (g.ring e f v (fun a h => (b a h).small))
  let A' : ringOf W S := ⟨_,SigmaMagnolia.from_coord ab⟩
  let Q' : ringOf W S := ⟨_,SigmaMagnolia.from_coord qb⟩
  let P' : ringOf W S := ⟨_,SigmaMagnolia.from_coord pb⟩
  let x₀ : closure W S := ⟨_,SigmaMagnolia.constant W a₀ q₀ r₀⟩
  have u₀ := SigmaMagnolia.weights rfl a₀ q₀ r₀
  apply SigmaAzalea.excluded (φ:=φ.comp J) (A:=A') (Q:=Q') (P:=P') (X:=x₀)
    g.coeff b u₀ rfl i j rfl a₀ q₀ s₀ r₀
  · exact z
  · exact (g.ker _).mpr o
  · exact (g.ker _).mpr d
  · exact fun k => m (congrArg Subtype.val k)

#print axioms Site.excluded
end
end SigmaJasmine

/-! The output is nonzero for all the positive primary coordinates. -/

namespace SigmaJasmine
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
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
variable {x z w s : U u} {H F : Subfield (U u)}
variable {D : U u → U u} {ε C : ℝ}
open SigmaLookup (Base)
open SigmaEcho (localRing Short band price Operates Motion)
open SigmaContact (Flow ShortOrder)
variable {K : Subring (U u)} {k : ℕ}
open SigmaWren (square orders)
open SigmaEcho (residue pass either)
open SigmaSycamore (pair)

lemma nonzero (p : ∀ᶠ i in u,0< a i) : output (N u a) (N u q) (N u r) ≠ 0 := by
  let f (a : ℕ → ℕ) := (fun i => (a i:ℚ))
  have e : liftQ u (output (f a) (f q) (f r))=output (N u a) (N u q) (N u r) := by
    simp only [output,G,map_sub,map_mul,map_add,map_pow,map_one]
    rfl
  rw [←e]
  apply mk_ne_zero.mpr
  filter_upwards [p] with i k
  simp only [output,G,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.one_apply,f]
  have ha : (1:ℚ) < (a i:ℚ)+1 := by simpa using (show (0:ℚ)< a i by exact_mod_cast k)
  have hq : (1:ℚ) ≤ (q i:ℚ)^2+q i+1 := le_add_of_nonneg_left (by positivity)
  have hr : (1:ℚ) ≤ (r i:ℚ)^2+r i+1 := le_add_of_nonneg_left (by positivity)
  exact (sub_pos.mpr (ha.trans_le ((le_mul_of_one_le_right (by positivity) hq).trans
    (le_mul_of_one_le_right (by positivity) hr)))).ne'

#print axioms nonzero
end
end SigmaJasmine

/-! A moving prime at a balanced split prevents a stable negligible coefficient field containing the rate. -/

namespace SigmaJasmine
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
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
variable {x z w s : U u} {H F : Subfield (U u)}
variable {D : U u → U u} {ε C : ℝ}
open SigmaLookup (Base)
open SigmaEcho (localRing Short band price Operates Motion)
open SigmaContact (Flow ShortOrder)
variable {K : Subring (U u)} {k : ℕ}
open SigmaWren (square orders)
open SigmaEcho (residue pass either)
open SigmaSycamore (pair)

theorem conflict (l : Tendsto M u atTop) (g : Data u M a q r y)
    (mq : ∀ᶠ i in u,M i≤ q i) (mr : ∀ᶠ i in u,M i≤ r i)
    (n : x≠0) (o : square u a q r y)
    (m : Motion H D x a q r y) (le : F≤ Base l) (sub : F≤ H) (s : x∈F)
    (d : Operates F (localRing H y) D)
    (p : AlgebraicIndependent F (pair (source (N u a) (N u q) (N u r)) (N u q))) : False := by
  let K := localRing H y
  have incl : ∀ t : F,F.subtype t∈K := fun t => ⟨sub t.property,pass l g.py g.high (le t.property)⟩
  let _ : Algebra F K := (F.subtype.codRestrict K incl).toAlgebra
  have i : ∀ t : F,(algebraMap F K t).val=t.val := fun _ => rfl
  obtain ⟨L,_,_,_,φ,e⟩ := residue (F:=F) g.py K.subtype (fun w => w.property.2)
  let A : K := ⟨N u a,m.ma,nat_place ..⟩
  let Q : K := ⟨N u q,m.mq,nat_place ..⟩
  let R : K := ⟨N u r,m.mr,nat_place ..⟩
  let S : F := ⟨x,s⟩
  have f := d.flow i
  let _ : Algebra ℚ K := ((algebraMap F K).comp (algebraMap ℚ F)).toAlgebra
  have v : (output A Q R).val/N u y^2∈place u y := o
  have g₀ := orders l g.py g.high g.lower g.ba le i e (A:=A) rfl v
  have g₁ := orders l g.py g.high mq g.bq le i e (A:=Q) rfl v
  have g₂ := orders l g.py g.high mr g.br le i e (A:=R) rfl v
  have j : D (N u a)=(-2*(1+S)) • N u a := by
    rw [Algebra.smul_def]
    change D _=F.subtype (-2*(1+S))*_
    simpa only [map_mul,map_neg,map_ofNat,map_add,map_one] using! m.da
  have n₀ : S≠0 := fun h => n (congrArg Subtype.val h)
  have h : Site l φ d.op := by
    refine ⟨g.py,g.high,le,i,e,f,?_⟩
    refine SigmaYew.moving (φ:=φ) (s:=S) f ?_ n₀ ?_ ?_ ?_
      g₀.1 g₁.1 g₂.1 ((e _).mpr m.out) g₁.2 g₂.2
    · exact Subtype.ext m.dq
    · rw [Algebra.smul_def]
      exact Subtype.ext m.dr
    · rw [Algebra.smul_def]
      exact Subtype.ext j
    · exact (either g.py g.pq g.pr g.dis).imp (fun h => mt (e Q).mp h) (fun h => mt (e R).mp h)
  apply h.excluded (A:=A) (Q:=Q) (P:=R) (σ:=S) (SigmaMyrtle.flow d) (fun _ => rfl) sub
    j m.dq n₀ m.dr p (SigmaWren.dependence l g mq mr n o m le sub s d) _
    (primary l g.ba g.bq g.br) (g.bq.short l) m.out m.der
  · exact nonzero (((l.eventually (eventually_gt_atTop 0)).and g.lower).mono
      fun _ u => u.1.trans_le u.2)
  · rintro z (rfl|rfl|rfl)
    · exact SigmaAzalea.inBand l g.ba g.lower
    · exact SigmaAzalea.inBand l g.bq mq
    · exact SigmaAzalea.inBand l g.br mr

#print axioms conflict
end
end SigmaJasmine

/-! Read the primary product and the first prime as a pair over every smaller coefficient field. -/

namespace SigmaJasmine
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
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
variable {x z w s : U u} {H F : Subfield (U u)}
variable {D : U u → U u} {ε C : ℝ}
open SigmaLookup (Base)
open SigmaEcho (localRing Short band price Operates Motion)
open SigmaContact (Flow ShortOrder)
variable {K : Subring (U u)} {k : ℕ}
open SigmaWren (square orders)
open SigmaEcho (residue pass either)
open SigmaSycamore (pair)
open SigmaMyrtle (values points product weight)
open SigmaBracketBound (baseField)
open SigmaPoplar (At)
variable {X L B p : ℕ → ℕ}

lemma independent (k : SigmaMyrtle.Array u X M L B p) (miss : ∀ i,¬Squarefree (X i))
    (t : At u X M L B p a q r) (c : F≤ Base k.top) :
    AlgebraicIndependent F (pair (source (N u a) (N u q) (N u r)) (N u q)) := by
  let _ : Algebra F (baseField k.top) :=
    (F.subtype.codRestrict (baseField k.top) (fun x => c x.property)).toAlgebra
  have : IsScalarTower F (baseField k.top) (U u) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have j := k.free miss t (m:=1) (n:=0) (.inl one_ne_zero)
  have e : values u (points a q r 1 0) =
      pair (source (N u a) (N u q) (N u r)) (N u q) := by
    funext b
    cases b
    · rw [weight,zpow_one,zpow_zero,mul_one]
      rfl
    · exact product ..
  rw [e] at j
  exact j.restrictScalars (algebraMap F (baseField k.top)).injective

theorem exclude (k : SigmaMyrtle.Array u X M L B p) (miss : ∀ i,¬Squarefree (X i))
    (t : At u X M L B p a q r) (g : Data u M a q r y)
    (n : x≠0) (o : square u a q r y)
    (m : Motion H D x a q r y) (le : F≤ Base k.top) (sub : F≤ H) (s : x∈F)
    (d : Operates F (localRing H y) D) : False :=
  conflict k.top g (t.mono fun _ j => j.hq.1.le) (t.mono fun _ j => j.hr.1.le)
    n o m le sub s d (independent k miss t le)

#print axioms independent
#print axioms exclude
end
end SigmaJasmine

/-! Product samples rule out moving fields at arbitrarily small costs. -/

namespace SigmaJasmine
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X : ℕ → ℕ} {H B p a q r y : ℕ → ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : ℕ → Derivation ℚ (U u) (U u)} {G : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology


open SigmaMyrtle (collect)

theorem vanishing (l : Tendsto M u atTop) (h : Tendsto ε v (nhds 0)) (p₀ : ∀ i,0<ε i)
    (miss : ∀ i,¬Squarefree (X i)) (f : ∀ i,SigmaMyrtle.Array u X M (H i) (B i) (p i))
    (e : ∀ᶠ i in v,At u X M (H i) (B i) (p i) (a i) (q i) (r i))
    (g : ∀ᶠ i in v,Data u M (a i) (q i) (r i) (y i))
    (n : ∀ᶠ i in v,s i≠0) (o : ∀ᶠ i in v,square u (a i) (q i) (r i) (y i))
    (m : ∀ᶠ i in v,Motion (G i) (D i) (s i) (a i) (q i) (r i) (y i))
    (c : ∀ᶠ i in v,Control M (ε i) (G i) (D i))
    (b : ∀ᶠ i in v,Low u M (ε i) (s i)) :
    False := by
  have t := SigmaEcho.top v l p₀
  have w := motion m
  have i := below (tends v l) t (negligible l h)
  have d := Operates.of_motion w (action_add v D) (action_mul v D)
    (fun _ a z => controlled t c a z)
  have z : combine v u s∈small t :=
    (within t).mpr ⟨1,by simpa only [one_mul,Low] using b⟩
  have x := collect f v
  refine exclude x miss ?_ (data g) (neq.mpr n) (mix o) w
    (F:=family v G ⊓ small t) (inf_le_right.trans i) inf_le_left ⟨w.ms,z⟩ d
  apply often.mpr
  simpa only [At,joined] using e

#print axioms vanishing
end
end SigmaJasmine

/-! The minimum gain for the balanced case is bounded away from zero for the whole array class. -/

namespace SigmaJasmine
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q r y b : ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : Derivation ℚ (U u) (U u)} {G : Subfield (U u)}
variable {s : U u} {ε C : ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology
open SigmaQuota (Cells Row Wins slope monomial line)
variable {E L : IntermediateField ℚ (U u)}


open SigmaMyrtle (Starts)
open SigmaReef (Credit Full)
open SigmaFerry (Fresh)
open SigmaQuota (stable)

theorem uniform (l : Tendsto M u atTop) (miss : ∀ i,¬Squarefree (X i)) :
    ∃ C : ℝ,1≤ C ∧ ∀ (ε : ℝ) (_ : 0<ε) (_ : C*ε<2) (H B p a q r y : ℕ → ℕ)
      (G : Subfield (U u)) (D : Derivation ℚ (U u) (U u)) (s : U u),
      SigmaMyrtle.Array u X M H B p → At u X M H B p a q r →
      Data u M a q r y → s≠0 → square u a q r y →
      Motion G D s a q r y → Control M ε G D → Low u M ε s →
      False := by
  by_contra! h
  choose ε z k H B p a q r y G D s f e g n o m c b using
    fun i : ℕ => h ((i:ℝ)+1) (by simp)
  exact vanishing l (dwindles z k) z miss f (.of_forall e)
    (.of_forall g) (.of_forall n) (.of_forall o) (.of_forall m)
    (.of_forall c) (.of_forall fun i => (b i).1)

#print axioms uniform
end
end SigmaJasmine

/-! Every fresh balanced row in the array class has the same positive lower bound on earnings. -/

namespace SigmaJasmine
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q r y b : ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : Derivation ℚ (U u) (U u)} {G : Subfield (U u)}
variable {s : U u} {ε C : ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology
open SigmaQuota (Cells Row Wins slope monomial line)
variable {E L : IntermediateField ℚ (U u)}


open SigmaMyrtle (Starts)
open SigmaReef (Credit Full)
open SigmaFerry (Fresh)
open SigmaQuota (stable)

theorem gain (l : Tendsto M u atTop) (miss : ∀ i,¬Squarefree (X i)) :
    ∃ ε : ℝ, 0<ε ∧ ε<1 ∧ ∀ (a q r y b : ℕ → ℕ) (E : IntermediateField ℚ (U u)),
      Starts u X M a q r → Cells u M a q r y b → Fresh E a q r →
      Credit l E (N u q) ε := by
  obtain ⟨C,c,T⟩ := uniform l miss
  have p : 0< C+1 := by linarith
  let ε := 1/(C+1)
  have v : 0<ε := div_pos one_pos p
  have e : ε<1 := (div_lt_one p).mpr (by linarith)
  have t : C*ε<2 := by
    rw [show C*ε=C/(C+1) by unfold ε;ring]
    exact (div_lt_iff₀ p).mpr (by linarith)
  refine ⟨ε,v,e,?_⟩
  intro a q r y b E start g h
  obtain ⟨H,B,p₀,k,j⟩ := start
  obtain ⟨D,f,d⟩ := h.normalize
  have i := SigmaFerry.step g l
  have w := i.row h f d
  obtain ⟨n,o⟩ := SigmaFerry.direction w f h.fr h.fa
  refine ⟨i.short l,w.qnz,v.le,D,f,d,?_⟩
  apply Wins.earns
  by_contra m
  have a₀ := g.check l
  have r₀ := w.critical a₀ l (fun _ u => stable f d u) o e m
  apply T ε v t _ _ _ _ _ _ _ _ _ _ k j a₀.toData n _ r₀ (w.control m v.le) (w.slope_low m)
  unfold square
  rw [a₀.eq,mul_div_cancel_right₀ _ (pow_ne_zero _ (show N u y≠0 from SigmaPlace.prime_nz a₀.py))]
  exact SigmaPlace.nat_place ..

#print axioms gain
end
end SigmaJasmine

/-! Every well-ordered family of fresh balanced rows is finite, with a uniform cardinality bound. -/

namespace SigmaJasmine
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I : Type} [LinearOrder I] [WellFoundedLT I] {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q r y b : ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : Derivation ℚ (U u) (U u)} {G : Subfield (U u)}
variable {s : U u} {ε C : ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology
open SigmaQuota (Cells Row Wins slope monomial line)
variable {E L : IntermediateField ℚ (U u)}
variable {x₁ y₁ : U u} {d : ℤ}
open SigmaQuota (stable moves exchange)
open SigmaRank (ld)
open SigmaContact (source)
open SigmaFerry (Fresh)
open SigmaReef (Credit)
open SigmaQuota (Earns Window)
open SigmaEcho (band)
open SigmaSequence (desk Fuel)
open SigmaQuota (primes)
variable {S : Set (U u)} {β : ℝ} {Q R A₀ Y B₀ : I → ℕ → ℕ} {t : I → ℝ}
open SigmaMyrtle (Starts sum_credit)

theorem finite_rows (miss : ∀ i,¬Squarefree (X i)) (g : Fuel l S β)
    (h : ∀ i,Starts u X M (A₀ i) (Q i) (R i))
    (c : ∀ i,Cells u M (A₀ i) (Q i) (R i) (Y i) (B₀ i))
    (f : ∀ i,Fresh (desk S (primes u Q) i) (A₀ i) (Q i) (R i)) :
    Finite I ∧ ∃ ε : ℝ, 0<ε ∧ ∀ s : Finset I,(s.card:ℝ)*ε≤β := by
  obtain ⟨ε,p,_,e⟩ := gain l miss
  have w : ∀ i,Credit l (desk S (primes u Q) i) (primes u Q i) ε :=
    fun i => e _ _ _ _ _ _ (h i) (c i) (f i)
  obtain ⟨d,m⟩ := sum_credit (t:=fun _ => ε) g w
  have t := d.tendsto_cofinite_zero.eventually (gt_mem_nhds p)
  refine ⟨Set.finite_univ_iff.mp ((mem_cofinite.mp t).subset (fun _ _ a => lt_irrefl ε a)),ε,p,?_⟩
  exact fun s => by simpa using m s

#print axioms finite_rows
end
end SigmaJasmine
