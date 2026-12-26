import SigmaFrithAll

/-! Unequal logarithmic sizes and a residue obstruction at every moving prime of exponent below two. -/

/- Charge an actual limiting logarithmic size for each prime coordinate, without using a common bound. -/

namespace SigmaCape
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
open SigmaAzalea (entry rational based high singleton)
variable {T : Derivation F (U u) (U u)}

structure Price (l : Tendsto M u atTop) (x : U u) : Prop where
  small : x∈small (rate_top l)
  nz : x≠0
  fee : ∀ ε : ℝ,0<ε → ∀ᶠ j in u,cost (x.rep j) ≤ (level M x+ε)*rate M j
  large : 1≤ level M x

lemma price (l : Tendsto M u atTop) (b : N u a∈small (rate_top l))
    (p : ∀ᶠ j in u,M j≤ a j) : Price l (N u a) := by
  have v := (l.eventually (eventually_gt_atTop 0)).and p
  have n : N u a≠0 :=
    mk_ne_zero.mpr (v.mono fun _ z => by exact_mod_cast (z.1.trans_le z.2).ne')
  refine ⟨b,n,?_,ge_of_tendsto (SigmaChestnut.limit (l:=l) b n) ?_⟩
  · intro ε e
    have h := (SigmaChestnut.limit (l:=l) b n).eventually (gt_mem_nhds
      (show level M (N u a) < level M (N u a)+ε from lt_add_of_pos_right _ e))
    filter_upwards [v,(rate_top l).eventually (eventually_gt_atTop 0),
      eventually_rep_mk u (fun j => (a j:ℚ)),h] with j x t k y
    have d := x.1.trans_le x.2
    have z : (N u a).rep j=(a j:ℚ) := k
    change SigmaChestnut.index M (N u a) j < _ at y
    rw [SigmaChestnut.index,z,Rat.cast_natCast,div_lt_iff₀ t] at y
    rw [z]
    exact (cost_rad d).trans ((log_le_nat (show 0< rad (a j) from Nat.radical_pos _)
      (Nat.le_of_dvd d UniqueFactorizationMonoid.radical_dvd_self)).trans y.le)
  filter_upwards [v,(rate_top l).eventually (eventually_gt_atTop 0),
    eventually_rep_mk u (fun j => (a j:ℚ))] with j e r k
  rw [SigmaChestnut.index,show (N u a).rep j=(a j:ℚ) from k,Rat.cast_natCast,
    le_div_iff₀ r,one_mul]
  exact Real.log_le_log (by exact_mod_cast e.1) (by exact_mod_cast e.2)

lemma account (c : Price l w) (b : Price l x) (d : Price l z) :
    level M (source w x z) = level M w+2*(level M x+level M z) := by
  have g := mul_mem b.small d.small
  have n := mul_ne_zero b.nz d.nz
  rw [source,pow_two,SigmaChestnut.multiply (l:=l) c.small (mul_mem g g)
    c.nz (mul_ne_zero n n),SigmaChestnut.multiply (l:=l) g g n n,
    SigmaChestnut.multiply (l:=l) b.small d.small b.nz d.nz]
  ring

#print axioms price
#print axioms account

end
end SigmaCape

/- A polynomial dependence for three primes with logarithmic sizes strictly less than two.
The primes need not have a common limiting size. We use the local argument of SigmaWren
and the variable-degree multiplicity estimate of SigmaEstuary. -/

namespace SigmaSkerry
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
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
open SigmaContact (Flow ShortOrder box powers source output Resonance)
open SigmaLookup (Base)
open SigmaDenominators (regular cost mem_regular cost_le cost_pos nat_mem)
open SigmaSum (size size_mul size_sub)
open SigmaExcess (den_eq split_height)
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w : U u} {c d : ℝ} {p : ∀ᶠ i in u,(y i).Prime}
variable {H F : Subfield (U u)} {K : Subring (U u)} {T : ℕ → ℝ}
variable {D : U u → U u}
open SigmaEcho
open SigmaYew (First Deeper)
open SigmaChestnut (level)
open SigmaCape (Price)
open SigmaWren (low_ratio high_ratio square)
open scoped Topology

lemma below (c : Price l (N u a)) {v : ℝ} (h : level M (N u a) < v) :
    ∀ᶠ i in u, rate a i ≤ v * rate M i := by
  filter_upwards [(SigmaChestnut.limit (l:=l) c.small c.nz).eventually (gt_mem_nhds h),
    (rate_top l).eventually (eventually_gt_atTop 0),
    eventually_rep_mk u (fun i => (a i:ℚ))] with i t hi e
  change SigmaChestnut.index M (N u a) i < v at t
  rw [SigmaChestnut.index, show (N u a).rep i=(a i:ℚ) from e, Rat.cast_natCast,
    div_lt_iff₀ hi] at t
  exact t.le

lemma short (c : Price l (N u a)) : Short l (level M (N u a)) (N u a) := by
  refine short_mk.mpr ⟨nat_mem l a,?_⟩
  intro ε p
  filter_upwards [below c (lt_add_of_pos_right _ p)] with i h
  rw [size,Rat.cast_natCast,max_eq_right (Real.log_natCast_nonneg _)]
  rw [add_mul] at h
  exact sub_le_iff_le_add'.mpr h

lemma sized (c : Price l (N u a)) (h : level M (N u a)<2) :
    SigmaEstuary.Sized 1 u M a := by
  unfold SigmaEstuary.Sized
  norm_num
  exact below c h

lemma once (p : ∀ᶠ i in u,(y i).Prime) (b : ∀ᶠ i in u,M i≤ y i)
    (n : x≠0) (h : Short l c x) (hc : c<2) : x/N u y^2∉place u y := by
  intro t
  have a := price p n 2 t
  have d := h.height ((2-c)/2) (by linarith)
  obtain ⟨i,e,g,hp,k,v,w⟩ := (a.and (d.and (b.and ((l.eventually (eventually_gt_atTop 0)).and
    (((rate_top l).eventually (eventually_gt_atTop 0)).and
      (mk_ne_zero.mp (show liftQ u x.rep≠0 by rwa [mk_rep]))))))).exists
  have j : rate M i≤ rate y i :=
    Real.log_le_log (by exact_mod_cast k) (by exact_mod_cast hp)
  have f : log (x.rep i).num.natAbs ≤ OAI.NumberTheory.Transcendence.Arith.height (x.rep i) := by
    rw [SigmaLookup.height_log]
    exact Real.log_le_log (by exact_mod_cast Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr w))
      (by exact_mod_cast le_max_left ..)
  norm_num only [Nat.cast_ofNat] at e
  have hv := mul_lt_mul_of_pos_right hc v
  linarith only [e,g,hv,j,f]

lemma gap (l : Tendsto M u atTop) (p : ∀ᶠ i in u,(y i).Prime)
    (m : ∀ᶠ i in u,M i≤ y i) (h : ∀ᶠ i in u,M i≤ a i)
    (g : Price l (N u a)) (b : level M (N u a)<2) (e : x∈Base l) :
    N u a-x≠0 ∧ (N u a-x)/N u y^2∉place u y := by
  have n := sub_ne_zero.mpr (show N u a≠x from fun z => above l h (z.symm ▸ e))
  refine ⟨n,once (l:=l) p m n ?_ b⟩
  rw [sub_eq_add_neg]
  exact (short g).add ((constant (neg_mem e)).mono (by linarith only [g.large]))

lemma orders [Algebra F (localRing H y)] {R : Type} [Field R] [Algebra F R]
    (l : Tendsto M u atTop) (p : ∀ᶠ i in u,(y i).Prime)
    (m : ∀ᶠ i in u,M i≤ y i) (h : ∀ᶠ i in u,M i≤ a i)
    (g : Price l (N u a)) (b : level M (N u a)<2) (le : F≤ Base l)
    (i : ∀ t : F,(algebraMap F (localRing H y) t).val=t.val)
    {φ : localRing H y →ₐ[F] R}
    (e : ∀ z,φ z=0 ↔ Vanishes u y z.val)
    {A V : localRing H y} (a₀ : A.val=N u a) (v : V.val/N u y^2∈place u y) :
    First φ A ∧ Deeper φ A V := by
  have obs (t : F) : (A-algebraMap F (localRing H y) t).val≠0 ∧
      (A-algebraMap F (localRing H y) t).val/N u y^2∉place u y := by
    change A.val-(algebraMap F (localRing H y) t).val≠0 ∧
      (A.val-(algebraMap F (localRing H y) t).val)/N u y^2∉place u y
    rw [a₀,i]
    exact gap l p m h g b (le t.property)
  constructor
  · intro t c
    obtain ⟨n,r⟩ := obs t
    have b : A-algebraMap F (localRing H y) t≠0 := fun a => n (congrArg Subtype.val a)
    refine ⟨b,fun z j => divides b ?_⟩
    exact low_ratio p r ((e _).mp (SigmaYew.difference c)) ((e _).mp j)
  · intro t c z j
    obtain ⟨n,r⟩ := obs t
    exact (e z).mpr (high_ratio p r ((e _).mp (SigmaYew.difference c)) v n
      (congrArg Subtype.val j))

lemma relation {F R K : Type} [Field F] [CommRing K] [Algebra F K] [Algebra ℚ K]
    [Field R] [Algebra F R] {D : K →+ K} {φ : K →ₐ[F] R} {a q r : K} {s : F}
    {width : ℕ} [CharZero F] [IsDomain K]
    (w : Flow F D) (ch : ∀ x y : K,x∣y ∨ y∣x) (uv : ∀ x,φ x≠0 → IsUnit x)
    (p : D q=q) (s₀ : s≠0) (s₁ : 1+s≠0) (h : D r=s • r) (e : D a=(-2*(1+s)) • a)
    (i : φ q≠0 ∨ φ r≠0)
    (ia : First φ a) (ix : First φ q) (iy : First φ r)
    (o : φ (output a q r)=0) (l : φ (D (output a q r))=0)
    (u : Deeper φ q (output a q r)) (v : Deeper φ r (output a q r))
    (g : ∀ b∈SigmaContact.box F a q r (SigmaEstuary.degree width),b≠0 → ∀ t,φ t=0 → ¬t^(SigmaEstuary.limit width)∣b) :
    ¬LinearIndependent F (SigmaContact.powers a q r (SigmaEstuary.degree width)) := by
  let _ : CharZero R := Algebra.charZero_of_charZero F R
  obtain ⟨t,z,m⟩ := SigmaYew.moving w p s₀ h e i ia ix iy o u v
  apply SigmaEstuary.wide_dependence (width:=width) w s₁ e p h o l _ z m
  intro b b₀ n
  exact SigmaEcho.divide (fun _ k => SigmaEcho.generator w ch uv m k) _ (g _ b₀ n t z)

lemma transfer [Algebra F K] {d : ℕ} (i : ∀ t : F,(algebraMap F K t).val=t.val)
    {A Q R : K} (u₁ : A.val=N u a) (u₂ : Q.val=N u q) (u₃ : R.val=N u r)
    (h : ¬LinearIndependent F (powers A Q R d)) :
    ¬LinearIndependent F (powers (N u a) (N u q) (N u r) d) := by
  let f : K →ₗ[F] U u := {
    toFun := K.subtype
    map_add' := fun _ _ => rfl
    map_smul' := by
      intro t v
      simp only [Algebra.smul_def,RingHom.id_apply,Subring.subtype_apply,Subring.coe_mul,i]
      rfl }
  have e : f ∘ powers A Q R d=powers (N u a) (N u q) (N u r) d := by
    funext j
    change (powers A Q R d j).val=_
    rw [←u₁,←u₂,←u₃]
    rfl
  intro g
  exact h (LinearIndependent.of_comp f (e.symm ▸ g))

theorem dependence (l : Tendsto M u atTop) (g : SigmaEstuary.Packet 8 u M a q r y)
    (mq : ∀ᶠ i in u,M i≤ q i) (mr : ∀ᶠ i in u,M i≤ r i)
    (ga : Price l (N u a)) (gq : Price l (N u q)) (gr : Price l (N u r))
    (ca : level M (N u a)<2) (cq : level M (N u q)<2) (cr : level M (N u r)<2)
    (n : x≠0) (o : square u a q r y)
    (m : Motion H D x a q r y) (le : F≤ Base l) (sub : F≤ H) (s : x∈F)
    (d : Operates F (localRing H y) D) :
    ¬LinearIndependent F (powers (N u a) (N u q) (N u r) (SigmaEstuary.degree 1)) := by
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
  have g₀ := orders l g.py g.high g.lower ga ca le i e (A:=A) rfl v
  have g₁ := orders l g.py g.high mq gq cq le i e (A:=Q) rfl v
  have g₂ := orders l g.py g.high mr gr cr le i e (A:=R) rfl v
  apply transfer i (A:=A) (Q:=Q) (R:=R) rfl rfl rfl
  refine relation (width:=1) (φ:=φ) (s:=S) f (chain g.py)
    (fun w h => unit g.py w (mt (e w).mpr h)) ?_ ?_ ?_ ?_ ?_ ?_
    g₀.1 g₁.1 g₂.1 ((e _).mpr m.out) ((e _).mpr m.der) g₁.2 g₂.2 ?_
  · exact Subtype.ext m.dq
  · exact fun h => n (congrArg Subtype.val h)
  · exact fun h => m.ns (congrArg Subtype.val h)
  · rw [Algebra.smul_def]
    exact Subtype.ext m.dr
  · rw [Algebra.smul_def]
    apply Subtype.ext
    rw [Subring.coe_mul,i]
    change D (N u a)=F.subtype (-2*(1+S))*N u a
    simpa only [map_mul,map_neg,map_ofNat,map_add,map_one] using! m.da
  · exact (either g.py g.pq g.pr g.dis).imp (fun h => mt (e Q).mp h) (fun h => mt (e R).mp h)
  · intro w hw n t ht
    exact SigmaEstuary.no_power (width:=1) g.py g.high inf_le_right n (SigmaEstuary.box_height l le i
      (sized ga ca) (sized gq cq) (sized gr cr)
      (A:=A) (Q:=Q) (R:=R) rfl rfl rfl hw) ((e t).mp ht)

#print axioms below
#print axioms short
#print axioms sized
#print axioms once
#print axioms gap
#print axioms orders
#print axioms relation
#print axioms transfer
#print axioms dependence

end
end SigmaSkerry

/- The logarithmic derivative costs at most the sum of the two chosen coordinate sizes. -/

namespace SigmaCape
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
open SigmaAzalea (entry rational based high singleton)
variable {T : Derivation F (U u) (U u)}

lemma ceiling (f : F≤ Base l) (b : Price l x) (d : Price l z) (v : T z=0) (e : T x=x)
    (m : w≠0) (i : IsAlgebraic (adjoin F {x,z}) w) (a : T w/w∈small (rate_top l))
    (h : T w/w≠0) : level M (T w/w) ≤ level M x + level M z := by
  by_contra! t
  obtain ⟨ε,p,g⟩ : ∃ ε : ℝ,0<ε ∧ level M x+level M z+3*ε < level M (T w/w) :=
    ⟨(level M (T w/w)-level M x-level M z)/4,by linarith,by linarith⟩
  have r := d.large
  have uf : Fuel l (insert z (F : Set (U u))) (level M z+ε) := by
    have k : Fuel l (F : Set (U u)) 0 := (zero_fuel l).restrict f
    simpa only [zero_add] using k.insert d.small (by linarith : 0≤ level M z+ε) (d.fee ε p)
  have j : Credit l (adjoin ℚ (insert z (F : Set (U u)))) x (level M z+2*ε) := by
    refine ⟨b.small,b.nz,by linarith,rational T,based v,e,
      SigmaAzalea.earn b.nz m h e (SigmaQuota.enters _ _) (entry (F:=F) (x:=x) (z:=z) i) ?_⟩
    filter_upwards [(SigmaChestnut.limit (l:=l) a h).eventually (Ioi_mem_nhds g),
        (rate_top l).eventually (eventually_gt_atTop 0),b.fee ε p] with j y t w₀
    have k := (lt_div_iff₀ t).mp y
    change _ ≤ log (((T w/w).rep j):ℝ) - cost (x.rep j)
    linarith only [w₀,k]
  linarith [singleton uf j]

lemma less {y : U u} (f : F≤ Base l) (c : Price l w) (b : Price l x)
    (d : Price l z) (p : T z=0) (e : T x=x)
    (i : IsAlgebraic (adjoin F {x,z}) w) (a : T w/w∈small (rate_top l))
    (n : y≠0) (g : 5≤ level M y) (k : 2*(level M x+level M z)< level M y) :
    value M (T w/w)^2 < value M y := by
  by_cases u : T w/w = 0
  · rw [u,SigmaChestnut.zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact zero_lt_one.trans (high n g)
  rw [← NNReal.coe_lt_coe,NNReal.coe_pow,SigmaChestnut.eval _ n,SigmaChestnut.eval _ u,
    pow_two,← Real.exp_add,Real.exp_lt_exp]
  linarith only [k,ceiling f b d p e c.nz i a u]

#print axioms ceiling
#print axioms less

end
end SigmaCape

/- A bound for every permutation from strict pairwise inequalities on the logarithmic sizes. -/

namespace SigmaCape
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
open SigmaAzalea (entry rational based high singleton)
variable {T : Derivation F (U u) (U u)}
open SigmaContact (Flow)
variable {δ : U u →+ U u} {W : Flow F δ} {B : Subfield (U u)}
variable {X : SigmaMagnolia.closure W S}
open SigmaAzalea (generated directions)

def placeAt (W : Flow F δ) (f : F≤ Base l) (b : ∀ z∈S,Price l z) :
    Valuation (SigmaMagnolia.closure W S) ℝ≥0 :=
  SigmaChestnut.valuation (l:=l) (SigmaMagnolia.closure W S).subtype
    (fun x => generated (f.trans (little_le _)) (fun z h => (b z h).small) x.property.1)

lemma integers (W : Flow F δ) (f : F≤ Base l) (b : ∀ z∈S,Price l z) :
    placeAt W f b 2=1 ∧ placeAt W f b 3=1 := by
  constructor
  · change value M (2 : U u)=1
    exact SigmaChestnut.constant (l:=l) (by exact ofNat_mem _ _) (by norm_num)
  · change value M (3 : U u)=1
    exact SigmaChestnut.constant (l:=l) (by exact ofNat_mem _ _) (by norm_num)

theorem cost_bound (f : F≤ Base l) (b : ∀ z∈S,Price l z)
    (n : X.val ≠ 0) (g : 5≤ level M X.val)
    (t : ∀ x∈S,∀ z∈S,x≠z → 2*(level M x + level M z)< level M X.val) :
    SigmaMagnolia.Cost (placeAt W f b) X := by
  intro a q r e j T tq tr c v
  have i : c.val ∈ small (rate_top l) :=
    generated (f.trans (little_le _)) (fun z h => (b z h).small) c.property.1
  have ca : Price l a := b a (by rw [e];simp)
  have cq : Price l q := b q (by rw [e];simp)
  have cr : Price l r := b r (by rw [e];simp)
  change value M c.val^2 < value M X.val
  rw [v] at i ⊢
  have ne : q ≠ r := by
    intro eq
    rw [← eq,tq] at tr
    exact cq.nz tr
  exact less (l:=l) (F:=F) (T:=T) f ca cq cr tr tq j i n g (t q (by rw [e];simp) r (by rw [e];simp) ne)

#print axioms placeAt
#print axioms integers
#print axioms cost_bound

end
end SigmaCape

/- When the single prime has exponent below two, every pair meets the strict valuation test. -/

namespace SigmaCape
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
open SigmaAzalea (entry rational based high singleton)
variable {T : Derivation F (U u) (U u)}
open SigmaContact (Flow)
variable {δ : U u →+ U u} {W : Flow F δ} {B : Subfield (U u)}
variable {X : SigmaMagnolia.closure W S}
open SigmaAzalea (generated directions)
open SigmaMagnolia (ringOf Weights primary)
open SigmaSycamore (pair)
open SigmaContact (powers)
variable {R : Type} [Field R] [Algebra F R] [CharZero R]
variable {φ : ringOf W S →ₐ[F] R}
variable {A Q P : ringOf W S} {σ : F}

theorem excluded {d₀ : ℕ} (f : F≤ Base l) (b : ∀ z∈S,Price l z)
    (u₀ : Weights F δ S) (i : S={A.val,Q.val,P.val})
    (low : level M A.val < 2)
    (e : AlgebraicIndependent F (pair (source A.val Q.val P.val) Q.val))
    (h : ¬LinearIndependent F (powers A.val Q.val P.val d₀))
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
    rw [x₀,account (b _ c) (b _ v) (b _ g)]
    linarith only [(b _ c).large,(b _ v).large,(b _ g).large]
  have k := cost_bound f b (X:=X) n y (by
    intro x hx z hz hne
    rw [i] at hx hz
    rw [x₀,account (b _ c) (b _ v) (b _ g)]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hz
    rcases hx with hx|hx|hx <;> rcases hz with hz|hz|hz <;> rw [hx,hz] at hne ⊢ <;>
      first | exact (hne rfl).elim | linarith only [low,(b _ c).large,(b _ v).large,(b _ g).large])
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
end SigmaCape

/- A linear order bound with arbitrary natural coefficient suffices for transcendence in the residue. -/

namespace SigmaCape
noncomputable section
open Module SigmaContact
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Field R]
variable [Algebra F K] [Algebra F R]
variable {z t y x : K} {φ : K →ₐ[F] R} {D T Z : K →+ K}
variable {d : ℕ} {q : K}
open Algebra
open SigmaSycamore

theorem survival {C : ℕ} (hC : 1≤ C) [CharZero R] (h : AlgebraicIndependent F (pair x q)) (f : Flow F D)
    (b : D x = 0) (e : D q=q) (v : φ t=0) (c : φ (D t)≠0)
    (o : ∀ d, ShortOrder φ t (C*d+1) (rect F x q d)) :
    Transcendental F (φ x) ∨ Transcendental F (φ q) := by
  by_contra! g
  let B := Algebra.adjoin F ({φ x,φ q} : Set R)
  have i : IsAlgebraic F (φ x) := not_not.mp g.1
  have j : IsAlgebraic F (φ q) := not_not.mp g.2
  have : FiniteDimensional F B :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (by simp) (by
      rintro _ (rfl|rfl)
      · exact i.isIntegral
      · exact j.isIntegral)
  let n := finrank F B.toSubmodule
  let d := C*n
  have k := f.compare (U:=B.toSubmodule) (fun _ u => invariant f b e u)
    (fun _ u => contained φ u) (o d) v c
  rw [size h] at k
  change (C*n+1)^2 ≤ (C*(C*n)+1)*n at k
  nlinarith [Nat.mul_le_mul_right n hC]

#print axioms survival

end
end SigmaCape

/- For the three unequal coordinates the residue still preserves a transcendental primary element. -/

namespace SigmaCape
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
open SigmaSycamore (rect pair pairPowers)
open SigmaJasmine (Site order)
open SigmaChestnut (level)

lemma rect_bound (l : Tendsto M u atTop) (p : ∀ᶠ i in u,(y i).Prime)
    (b : ∀ᶠ i in u,M i≤ y i) (s : K≤ place u y) {X t : K} (n : X≠0)
    (h : Short l (12*k) X.val) (v : Vanishes u y t.val) : ¬t^(12*k+1)∣X := by
  refine order l p b s n ?_ v
  filter_upwards [h.height (1/2) (by norm_num),
    (rate_top l).eventually (eventually_gt_atTop 0)] with i a r
  push_cast
  linarith only [a,r]

lemma rectangle [Algebra F K] {X Q t : K}
    (v : F≤ Base l) (e : ∀ c : F,(algebraMap F K c).val=c.val)
    (i : Short l 10 X.val) (j : Short l 2 Q.val)
    (h : t ∈ rect F X Q k) : Short l (12*k) t.val := by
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

lemma residue_trans (g : Site l φ V)
    (i : Short l 10 X.val) (j : Short l 2 Q.val)
    (h : AlgebraicIndependent F (pair X.val Q.val)) (p : V X=0) (d : V Q=Q) :
    Transcendental F (φ X) ∨ Transcendental F (φ Q) := by
  let f : localRing H y →ₐ[F] U u :=
    { (localRing H y).subtype with commutes' := g.scalars }
  have a : AlgebraicIndependent F (pair X Q) := by
    apply AlgebraicIndependent.of_comp f
    have b : f ∘ pair X Q=pair X.val Q.val := by funext k;cases k <;> rfl
    rwa [b]
  obtain ⟨t,b,c⟩ := g.move
  apply survival (C:=12) (by decide) a g.flow p d b c
  intro k Y m n
  exact divide (g.gen c) (12*k+1) (rect_bound l g.prime g.above inf_le_right n
    (rectangle g.coeff g.scalars i j m) ((g.ker t).mp b))

#print axioms rect_bound
#print axioms rectangle
#print axioms residue_trans

end
end SigmaCape

/- Exclude a transverse place with a dependent triple, independent input and moving prime. -/

namespace SigmaCape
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
open SigmaSycamore (rect pair pairPowers)
open SigmaJasmine (Site order)
open SigmaChestnut (level)
variable {δ : U u →+ U u} {W : Flow F δ} {S : Set (U u)}
open SigmaMagnolia (ringOf closure)
open SigmaAzalea (InBand)
open SigmaContact (powers)
variable {σ : F}

theorem site {d₀ : ℕ} (g : Site l φ V) (W : Flow F δ)
    (e : ∀ t : localRing H y,(V t).val=δ t.val) (f : F≤ H)
    (a₀ : δ A.val=(-2*(1+σ)) • A.val) (q₀ : δ Q.val=Q.val)
    (s₀ : σ ≠ 0) (r₀ : δ P.val=σ • P.val)
    (i : AlgebraicIndependent F (pair (source A.val Q.val P.val) Q.val))
    (j : ¬LinearIndependent F (powers A.val Q.val P.val d₀))
    (b : ∀ z∈({A.val,Q.val,P.val} : Set (U u)),Price l z)
    (low : level M A.val < 2)
    (x : Short l 10 (source A.val Q.val P.val))
    (q : Short l 2 Q.val)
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
  have z := residue_trans g (X:=source A Q P) (Q:=Q) x q i
    (Subtype.ext ((e _).trans (SigmaMagnolia.fixed W a₀ q₀ r₀)))
    (Subtype.ext ((e _).trans q₀))
  let J := g.lift (W:=W) (g.ring e f v (fun a h => (b a h).small))
  let A' : ringOf W S := ⟨_,SigmaMagnolia.from_coord ab⟩
  let Q' : ringOf W S := ⟨_,SigmaMagnolia.from_coord qb⟩
  let P' : ringOf W S := ⟨_,SigmaMagnolia.from_coord pb⟩
  let x₀ : closure W S := ⟨_,SigmaMagnolia.constant W a₀ q₀ r₀⟩
  have u₀ := SigmaMagnolia.weights rfl a₀ q₀ r₀
  apply SigmaCape.excluded (φ:=φ.comp J) (A:=A') (Q:=Q') (P:=P') (X:=x₀)
    g.coeff b u₀ rfl low i j rfl a₀ q₀ s₀ r₀
  · exact z
  · exact (g.ker _).mpr o
  · exact (g.ker _).mpr d
  · exact fun k => m (congrArg Subtype.val k)

#print axioms site

end
end SigmaCape

/- Exclude algebraic independence below the square threshold for every prime. -/

namespace SigmaCape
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
open SigmaJasmine (Site)
open SigmaChestnut (level)

theorem conflict (l : Tendsto M u atTop) (g : SigmaEstuary.Packet 8 u M a q r y)
    (mq : ∀ᶠ i in u,M i≤ q i) (mr : ∀ᶠ i in u,M i≤ r i)
    (ga : Price l (N u a)) (gq : Price l (N u q)) (gr : Price l (N u r))
    (ca : level M (N u a)<2) (cq : level M (N u q)<2) (cr : level M (N u r)<2)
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
  have g₀ := SigmaSkerry.orders l g.py g.high g.lower ga ca le i e (A:=A) rfl v
  have g₁ := SigmaSkerry.orders l g.py g.high mq gq cq le i e (A:=Q) rfl v
  have g₂ := SigmaSkerry.orders l g.py g.high mr gr cr le i e (A:=R) rfl v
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
  have q₂ : Short l 2 (N u q) := (SigmaSkerry.short gq).mono cq.le
  have r₂ : Short l 2 (N u r) := (SigmaSkerry.short gr).mono cr.le
  have a₂ : Short l 2 (N u a) := (SigmaSkerry.short ga).mono ca.le
  have primary : Short l 10 (source (N u a) (N u q) (N u r)) := by
    apply Short.mono (a₂.mul ((q₂.mul r₂).pow 2))
    norm_num
  apply site h (A:=A) (Q:=Q) (P:=R) (σ:=S) (SigmaMyrtle.flow d) (fun _ => rfl) sub
    j m.dq n₀ m.dr p (SigmaSkerry.dependence l g mq mr ga gq gr ca cq cr n o m le sub s d) _
    ca primary q₂ m.out m.der
  · exact SigmaJasmine.nonzero (((l.eventually (eventually_gt_atTop 0)).and g.lower).mono
      fun _ u => u.1.trans_le u.2)
  · rintro z (rfl|rfl|rfl)
    · exact ga
    · exact gq
    · exact gr

#print axioms conflict

end
end SigmaCape
