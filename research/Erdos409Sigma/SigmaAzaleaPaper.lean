import SigmaMagnoliaPaper
import SigmaMyrtlePaper
import SigmaSequenceInsert

/-! The logarithmic Jacobian bounds all ratios in the balanced band. -/

/-! Use the logarithmic ratio at infinity and the normalized prime at the finite places. -/

namespace SigmaAzalea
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
open SigmaQuota (Slot Earns line)
open SigmaLookup (Base)
open SigmaEcho (band)
open SigmaSequence (Fuel desk)
open SigmaReef (Credit)

lemma at_real (v : NumberField.InfinitePlace ℚ) (r : ℚ) :
    log ((Place.inf v).abv r) = log (r:ℝ) := by
  change log (v r)=_
  have j := congrArg log (v.map_ratCast r)
  rwa [Rat.cast_id,← Rat.norm_cast_real,Real.norm_eq_abs,Real.log_abs] at j

def options (q x : U u) : Slot → U u
  | none => q
  | some _ => x

lemma income (i : ℕ) (p : x.rep i ≠ 0) (m : z.rep i=1) :
    Admits (options x w) (options z s) i (log (s.rep i:ℝ)-SigmaUltralog.cost (x.rep i)) := by
  refine ⟨_,(hasMean_arch (P:=Place ℚ) (log (s.rep i:ℝ))).sub (fee_mean p),?_⟩
  intro v
  cases v with
  | inf v =>
    refine ⟨some .base,?_⟩
    have t (r : ℚ) : fee r (.inf v)=0 := le_antisymm (penalty_le ..) (penalty_nonneg ..)
    change arch _ _ - _ + _ ≤ _
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),t,t,sub_zero,add_zero,at_real]
    exact le_rfl
  | fin v =>
    refine ⟨none,?_⟩
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h;cases h)),
      options,options,m,map_one,Real.log_one,sub_add_cancel]

#print axioms at_real
#print axioms options
#print axioms income
end
end SigmaAzalea

/-! A large real logarithmic derivative pays for a singleton observation. -/

namespace SigmaAzalea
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
open SigmaQuota (Slot Earns line)
open SigmaLookup (Base)
open SigmaEcho (band)
open SigmaSequence (Fuel desk)
open SigmaReef (Credit)

lemma earn (n : x≠0) (m : w≠0) (z : ld D w≠0) (e : D x=x)
    (i : x∈H) (j : w∈H)
    (p : ∀ᶠ t in u,ε*rate M t ≤ log ((ld D w).rep t:ℝ)-SigmaUltralog.cost (x.rep t)) :
    Earns M H D ε := by
  have b : ld D x=1 := by rw [ld,e,div_self n]
  have k : (fun j => ld D (options x w j)) = options (ld D x) (ld D w) := by
    funext t
    cases t <;> rfl
  refine ⟨options x w,?_,?_,?_,?_⟩
  · rintro (_|_)
    · exact i
    · exact j
  · rintro (_|_)
    · exact n
    · exact m
  · rintro (_|_)
    · exact b.trans_ne one_ne_zero
    · exact z
  have t : ∀ᶠ j in u,(ld D x).rep j=1 := by
    rw [b];exact eventually_rep_mk u (fun _ => (1:ℚ))
  rw [k]
  filter_upwards [p,t,away n] with v a c d
  exact ⟨_,a,income v d c⟩

#print axioms earn
end
end SigmaAzalea

/-! A unit-size integer costs at most 1.001 logarithmic units. -/

namespace SigmaAzalea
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
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaQuota (Slot Earns line)
open SigmaLookup (Base)
open SigmaEcho (band)
open SigmaSequence (Fuel desk)
open SigmaReef (Credit)
open SigmaSequence (zero_fuel)
variable {F : Subfield (U u)} {S : Set (U u)}
open scoped Topology

lemma sizes (l : Tendsto M u atTop) (h : band u M a) (p : ∀ᶠ i in u,0< a i) :
    N u a∈small (rate_top l) ∧
    ∀ᶠ j in u,cost ((N u a).rep j) ≤ (1001/1000)*rate M j := by
  have v : ∀ᶠ j in u,height ((N u a).rep j) ≤ (1001/1000)*rate M j ∧
      cost ((N u a).rep j) ≤ (1001/1000)*rate M j := by
    filter_upwards [h,p,eventually_rep_mk u (fun i => (a i:ℚ))] with j b d e
    rw [show (N u a).rep j=(a j:ℚ) from e,log_nat d.ne']
    exact ⟨b,(cost_rad d).trans ((log_le_nat (show 0< rad (a j) from Nat.radical_pos _)
      (Nat.le_of_dvd d UniqueFactorizationMonoid.radical_dvd_self)).trans b)⟩
  exact ⟨mem_bddHeight.mpr ⟨1001/1000,v.mono fun _ e => e.1⟩,v.mono fun _ e => e.2⟩

lemma fuel (l : Tendsto M u atTop) (h : band u M r) (p : ∀ᶠ i in u,0< r i)
    (v : F≤ Base l) : Fuel l (insert (N u r) (F : Set (U u))) (1001/1000) := by
  obtain ⟨a,b⟩ := sizes l h p
  have k : Fuel l (F : Set (U u)) 0 := (zero_fuel l).restrict v
  simpa only [zero_add] using k.insert a (by norm_num : (0:ℝ)≤1001/1000) b

#print axioms sizes
#print axioms fuel
end
end SigmaAzalea

/-! One credit already cannot exceed the starting budget. -/

namespace SigmaAzalea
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
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaQuota (Slot Earns line)
open SigmaLookup (Base)
open SigmaEcho (band)
open SigmaSequence (Fuel desk)
open SigmaReef (Credit)
open SigmaSequence (zero_fuel)
variable {F : Subfield (U u)} {S : Set (U u)}
open scoped Topology

lemma singleton (g : Fuel l S C) (v : Credit l (adjoin ℚ S) x ε) : ε ≤ C := by
  let z : Unit → U u := fun _ => x
  have p : ∀ i, Credit l (desk S z i) (z i) ε := by
    intro i
    have t : Set.Iio i=∅ := by ext j; simp [Subsingleton.elim j i]
    simpa only [desk,t,Set.image_empty,Set.union_empty,z] using v
  simpa using (SigmaMyrtle.sum_credit (t:=fun _ => ε) g p).2 {()}

lemma cap (g : Fuel l S (1001/1000)) (v : ∀ t∈adjoin ℚ S,D t=0)
    (b : x∈small (rate_top l)) (n : x≠0) (m : w≠0) (h : ld D w≠0) (e : D x=x)
    (i : w∈line (adjoin ℚ S) x)
    (p : ∀ᶠ j in u,cost (x.rep j) ≤ (1001/1000)*rate M j) :
    ¬∀ᶠ j in u,(21/10)*rate M j ≤ log ((ld D w).rep j:ℝ) := by
  intro k
  have t : Credit l (adjoin ℚ S) x (1099/1000) := by
    refine ⟨b,n,by norm_num,D,v,e,earn n m h e (SigmaQuota.enters _ _) i ?_⟩
    filter_upwards [p,k] with j a d
    linarith only [a,d]
  have q := singleton g t
  norm_num at q

#print axioms singleton
#print axioms cap
end
end SigmaAzalea

/-! From a single observation to an upper bound at the real place. -/

namespace SigmaAzalea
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
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaQuota (Slot Earns line)
open SigmaLookup (Base)
open SigmaEcho (band)
open SigmaSequence (Fuel desk)
open SigmaReef (Credit)
open SigmaSequence (zero_fuel)
variable {F : Subfield (U u)} {S : Set (U u)}
open scoped Topology
open SigmaChestnut (value level)
open Real (exp)
open scoped NNReal

structure InBand (l : Tendsto M u atTop) (x : U u) : Prop where
  small : x∈small (rate_top l)
  nz : x≠0
  fee : ∀ᶠ j in u,cost (x.rep j) ≤ (1001/1000)*rate M j
  large : 1 ≤ level M x

lemma ceiling (g : Fuel l S (1001/1000)) (v : ∀ t∈adjoin ℚ S,D t=0)
    (b : InBand l x) (m : w≠0) (h : ld D w≠0) (e : D x=x)
    (i : w∈line (adjoin ℚ S) x)
    (a : ld D w ∈ small (rate_top l)) : level M (ld D w) ≤ 21/10 := by
  by_contra! t
  apply cap g v b.small b.nz m h e i b.fee
  filter_upwards [(SigmaChestnut.limit (l:=l) a h).eventually (Ioi_mem_nhds t),
    (rate_top l).eventually (eventually_gt_atTop 0)] with j r p
  exact ((lt_div_iff₀ p).mp r).le

#print axioms ceiling
end
end SigmaAzalea

/-! Change the coefficient field while keeping just one charged parameter. -/

namespace SigmaAzalea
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
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaQuota (Slot Earns line)
open SigmaLookup (Base)
open SigmaEcho (band)
open SigmaSequence (Fuel desk)
open SigmaReef (Credit)
open SigmaSequence (zero_fuel)
variable {F : Subfield (U u)} {S : Set (U u)}
open scoped Topology
open SigmaChestnut (value level)
open Real (exp)
open scoped NNReal
variable {T : Derivation F (U u) (U u)}

lemma entry (i : IsAlgebraic (adjoin F {x,z}) w) :
    w ∈ line (adjoin ℚ (insert z (F : Set (U u)))) x := by
  let G : IntermediateField ℚ (U u) := F.toIntermediateField (fun s => by
    rw [show algebraMap ℚ (U u) s=(s:U u) by simp]
    exact SubfieldClass.ratCast_mem F s)
  apply mem_acl.mpr
  rw [adjoinSet,adjoin_adjoin_left]
  have m : insert z (F : Set (U u)) ∪ {x} = (G:Set (U u)) ∪ {x,z} := by
    change insert z (F : Set (U u)) ∪ {x} = (F:Set (U u)) ∪ {x,z}
    ext u
    simp
  rw [m]
  exact (SigmaBracketBound.base_iff (K:=G)).mp i

def rational (T : Derivation F (U u) (U u)) : Derivation ℚ (U u) (U u) :=
  Derivation.mk' T.toLinearMap.toAddMonoidHom.toRatLinearMap T.leibniz

lemma based (p : T z=0) :
    ∀ b∈adjoin ℚ (insert z (F : Set (U u))), rational T b=0 := by
  intro b m
  apply SigmaMagnolia.zero_field _ m
  rintro t (rfl|h)
  · exact p
  exact T.map_algebraMap (⟨t,h⟩ : F)

lemma directions (F : Subfield (U u)) : SigmaMagnolia.Directions F (U u) := by
  intro B x h
  have i : AlgebraicIndependent B (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr h
  obtain ⟨P,j⟩ := derivation_of_independent i (fun _ => x)
  exact ⟨P.restrictScalars F,fun v n => P.map_algebraMap (⟨v,n⟩ : B),j ()⟩

#print axioms entry
#print axioms based
#print axioms directions
end
end SigmaAzalea

/-! The primary product has real logarithmic size at least five. -/

namespace SigmaAzalea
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
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaQuota (Slot Earns line)
open SigmaLookup (Base)
open SigmaEcho (band)
open SigmaSequence (Fuel desk)
open SigmaReef (Credit)
open SigmaSequence (zero_fuel)
variable {F : Subfield (U u)} {S : Set (U u)}
open scoped Topology
open SigmaChestnut (value level)
open Real (exp)
open scoped NNReal

lemma inBand (l : Tendsto M u atTop) (h : band u M a) (p : ∀ᶠ j in u,M j≤ a j) :
    InBand l (N u a) := by
  have v := (l.eventually (eventually_gt_atTop 0)).and p
  have t := sizes l h (v.mono fun _ z => z.1.trans_le z.2)
  have n : N u a≠0 :=
    mk_ne_zero.mpr (v.mono fun _ z => by exact_mod_cast (z.1.trans_le z.2).ne')
  refine ⟨t.1,n,t.2,ge_of_tendsto (SigmaChestnut.limit (l:=l) t.1 n) ?_⟩
  filter_upwards [v,(rate_top l).eventually (eventually_gt_atTop 0),
    eventually_rep_mk u (fun j => (a j:ℚ))] with j e r k
  rw [SigmaChestnut.index,show (N u a).rep j=(a j:ℚ) from k,Rat.cast_natCast,
    le_div_iff₀ r,one_mul]
  exact Real.log_le_log (by exact_mod_cast e.1) (by exact_mod_cast e.2)

lemma lower (c : InBand l w) (b : InBand l x) (d : InBand l z) :
    5 ≤ level M (source w x z) := by
  have g := mul_mem b.small d.small
  have n := mul_ne_zero b.nz d.nz
  rw [source,pow_two,SigmaChestnut.multiply (l:=l) c.small (mul_mem g g)
    c.nz (mul_ne_zero n n),SigmaChestnut.multiply (l:=l) g g n n,
    SigmaChestnut.multiply (l:=l) b.small d.small b.nz d.nz]
  linarith only [c.large,b.large,d.large]

#print axioms inBand
#print axioms lower
end
end SigmaAzalea

/-! Two normalized losses of at most 2.1 are strictly smaller than the product of size five. -/

namespace SigmaAzalea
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
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaQuota (Slot Earns line)
open SigmaLookup (Base)
open SigmaEcho (band)
open SigmaSequence (Fuel desk)
open SigmaReef (Credit)
open SigmaSequence (zero_fuel)
variable {F : Subfield (U u)} {S : Set (U u)}
open scoped Topology
open SigmaChestnut (value level)
open Real (exp)
open scoped NNReal
variable {T : Derivation F (U u) (U u)}

lemma high (n : x≠0) (g : 5≤ level M x) : 1 < value M x := by
  rw [← NNReal.coe_lt_coe,SigmaChestnut.eval _ n,NNReal.coe_one]
  exact Real.one_lt_exp_iff.mpr (by linarith)

lemma strict {y : U u} (n : x≠0) (g : 5≤ level M x) (p : y ≠ 0 → level M y ≤ 21/10) :
    value M y ^ 2 < value M x := by
  by_cases b : y = 0
  · rw [b,SigmaChestnut.zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact zero_lt_one.trans (high n g)
  rw [← NNReal.coe_lt_coe,NNReal.coe_pow,SigmaChestnut.eval _ n,SigmaChestnut.eval _ b,
    pow_two,← Real.exp_add,Real.exp_lt_exp]
  linarith only [g,p b]

theorem less {y : U u} (f : F≤ Base l) (c : InBand l w) (b : InBand l x)
    (d : InBand l z) (p : T z=0) (e : T x=x)
    (i : IsAlgebraic (adjoin F {x,z}) w) (a : T w/w∈small (rate_top l))
    (n : y≠0) (g : 5≤ level M y) : value M (T w/w)^2 < value M y := by
  have v : Fuel l (insert z (F : Set (U u))) (1001/1000) := by
    have k : Fuel l (F : Set (U u)) 0 := (zero_fuel l).restrict f
    simpa only [zero_add] using k.insert d.small (by norm_num : (0:ℝ)≤1001/1000) d.fee
  apply strict n g
  intro h
  exact ceiling (l:=l) (x:=x) (w:=w) (D:=rational T) v (based (T:=T) p) b c.nz
    h e (entry (F:=F) (x:=x) (z:=z) i) a

#print axioms high
#print axioms strict
#print axioms less
end
end SigmaAzalea

/-! Restrict the limiting logarithmic absolute value to the constants of the flow. -/

namespace SigmaAzalea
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
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaQuota (Slot Earns line)
open SigmaLookup (Base)
open SigmaEcho (band)
open SigmaSequence (Fuel desk)
open SigmaReef (Credit)
open SigmaSequence (zero_fuel)
variable {F : Subfield (U u)} {S : Set (U u)}
open scoped Topology
open SigmaChestnut (value level)
open Real (exp)
open scoped NNReal
variable {T : Derivation F (U u) (U u)}
open SigmaContact (Flow)
variable {δ : U u →+ U u} {W : Flow F δ} {B : Subfield (U u)}

lemma generated (h : F ≤ B) (s : ∀ x∈S,x∈B) (i : x ∈ adjoin F S) : x ∈ B := by
  induction i using IntermediateField.adjoin_induction with
  | mem y e => exact s _ e
  | algebraMap b => exact h b.property
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b
  | inv _ _ a => exact inv_mem a

def placeAt (W : Flow F δ) (f : F≤ Base l) (b : ∀ z∈S,InBand l z) :
    Valuation (SigmaMagnolia.closure W S) ℝ≥0 :=
  SigmaChestnut.valuation (l:=l) (SigmaMagnolia.closure W S).subtype
    (fun x => generated (f.trans (little_le _)) (fun z h => (b z h).small) x.property.1)

lemma integers (W : Flow F δ) (f : F≤ Base l) (b : ∀ z∈S,InBand l z) :
    placeAt W f b 2=1 ∧ placeAt W f b 3=1 := by
  constructor
  · change value M (2 : U u)=1
    exact SigmaChestnut.constant (l:=l) (by exact ofNat_mem _ _) (by norm_num)
  · change value M (3 : U u)=1
    exact SigmaChestnut.constant (l:=l) (by exact ofNat_mem _ _) (by norm_num)

#print axioms generated
#print axioms placeAt
#print axioms integers
end
end SigmaAzalea

/-! Every permutation satisfies the strict valuation estimate required by the gradient obstruction. -/

namespace SigmaAzalea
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
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaQuota (Slot Earns line)
open SigmaLookup (Base)
open SigmaEcho (band)
open SigmaSequence (Fuel desk)
open SigmaReef (Credit)
open SigmaSequence (zero_fuel)
variable {F : Subfield (U u)} {S : Set (U u)}
open scoped Topology
open SigmaChestnut (value level)
open Real (exp)
open scoped NNReal
variable {T : Derivation F (U u) (U u)}
open SigmaContact (Flow)
variable {δ : U u →+ U u} {W : Flow F δ} {B : Subfield (U u)}
variable {X : SigmaMagnolia.closure W S}

theorem cost_bound (f : F≤ Base l) (b : ∀ z∈S,InBand l z)
    (n : X.val ≠ 0) (g : 5≤ level M X.val) :
    SigmaMagnolia.Cost (placeAt W f b) X := by
  intro a q r e j T tq tr c v
  have i : c.val ∈ small (rate_top l) :=
    generated (f.trans (little_le _)) (fun z h => (b z h).small) c.property.1
  have ca : InBand l a := b a (by rw [e];simp)
  have cq : InBand l q := b q (by rw [e];simp)
  have cr : InBand l r := b r (by rw [e];simp)
  change value M c.val^2 < value M X.val
  rw [v] at i ⊢
  exact less (l:=l) (F:=F) (T:=T) f ca cq cr tr tq j i n g

#print axioms cost_bound
end
end SigmaAzalea

/-! Independent primary coordinates and a surviving residue prohibit a rank-two balanced logarithmic split. -/

namespace SigmaAzalea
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
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaQuota (Slot Earns line)
open SigmaLookup (Base)
open SigmaEcho (band)
open SigmaSequence (Fuel desk)
open SigmaReef (Credit)
open SigmaSequence (zero_fuel)
variable {F : Subfield (U u)} {S : Set (U u)}
open scoped Topology
open SigmaChestnut (value level)
open Real (exp)
open scoped NNReal
variable {T : Derivation F (U u) (U u)}
open SigmaContact (Flow)
variable {δ : U u →+ U u} {W : Flow F δ} {B : Subfield (U u)}
variable {X : SigmaMagnolia.closure W S}
open SigmaMagnolia (ringOf Weights primary)
open SigmaSycamore (pair)
open SigmaContact (powers)
variable {R : Type} [Field R] [Algebra F R] [CharZero R]
variable {φ : ringOf W S →ₐ[F] R}
variable {A Q P : ringOf W S} {σ : F}

theorem excluded (f : F≤ Base l) (b : ∀ z∈S,InBand l z)
    (u₀ : Weights F δ S) (i : S={A.val,Q.val,P.val})
    (e : AlgebraicIndependent F (pair (source A.val Q.val P.val) Q.val))
    (h : ¬LinearIndependent F (powers A.val Q.val P.val 72))
    (x₀ : X.val=source A.val Q.val P.val)
    (a₀ : δ A.val=(-2*(1+σ)) • A.val) (q₀ : δ Q.val=Q.val)
    (s₀ : σ ≠ 0) (r₀ : δ P.val=σ • P.val)
    (t : Transcendental F (φ (source A Q P)) ∨ Transcendental F (φ Q))
    (o : φ (output A Q P)=0) (d : φ (primary (w:=W) u₀ (output A Q P))=0)
    (m : output A Q P ≠ 0) : False := by
  have j : Q.val∈adjoin F S := SigmaMagnolia.inside Q.property
  have c : A.val∈S := i.ge (Or.inl rfl)
  have v : Q.val∈S := i.ge (Or.inr (Or.inl rfl))
  have g : P.val∈S := i.ge (Or.inr (Or.inr rfl))
  have n : X.val ≠ 0 := by
    rw [x₀,source]
    exact mul_ne_zero (b _ c).nz (pow_ne_zero _ (mul_ne_zero (b _ v).nz (b _ g).nz))
  have y : 5≤ level M X.val := by
    rw [x₀]
    exact lower (b _ c) (b _ v) (b _ g)
  have k := cost_bound f b (X:=X) n y
  obtain ⟨s₂,s₃⟩ := integers W f b
  apply SigmaMagnolia.obstruction (directions F) u₀ _ _ k i s₂ s₃ (high n y)
    x₀ a₀ q₀ s₀ r₀ t o d m
  · apply SigmaSycamore.at_least e
    intro j'
    cases j'
    · exact j
    · change source A.val Q.val P.val ∈ adjoin F S
      rw [← x₀];exact X.property.1
  rw [i]
  exact SigmaSycamore.upper h

#print axioms excluded
end
end SigmaAzalea
