import SigmaBasinAll
import SigmaInletWideAll
import SigmaBreakwaterRows
import SigmaRoadsteadEnd

/-! Prime first-coordinate orders, a conditional tangent estimate, and the seventh-power growth theorem. -/

/- The critical-place argument also rules out a vanishing first displacement at a nonzero linear coordinate. -/

namespace SigmaCrag
noncomputable section
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {x y a b q r u v z : K} {j i : F}
variable (ν : Valuation K Γ)
open SigmaYew

lemma drop_clash (t : Tip ν a a y z) (h : 1<ν (a+1)*ν (G y))
    (m : ν (x+x+1)=1) (p : ν (G x)<1) : Tangent a x y 0 z≠0 := by
  obtain ⟨c,d⟩ := tip ν t h
  intro e
  have f : (a+1)*G y*(x+x+1) = -(G x*((0:K)*G y+(a+1)*((y+y+1)*z))) := by
    unfold Tangent at e
    linear_combination e
  have g : ν ((0:K)*G y+(a+1)*((y+y+1)*z))≤ν (a+1)*ν (G y) := by
    refine (ν.map_add _ _).trans (max_le ?_ ?_)
    · rw [zero_mul,map_zero];exact zero_le
    · rw [map_mul]
      exact mul_le_mul_of_nonneg_left d zero_le
  have j := congrArg ν f
  rw [map_mul,map_mul,m,mul_one,Valuation.map_neg,map_mul] at j
  exact (mul_lt_of_lt_one_left (lt_trans zero_lt_one h) p).not_ge
    (j.le.trans (mul_le_mul_of_nonneg_left g zero_le))

theorem pure [IsAlgClosed F] [CharZero F] (t : Transcendental F x)
    (d : (a+1)*G x*G y=1) (m : a≠0) (n : z≠0)
    (p : Flat F (a*z^2*x^4)) (r : Flat F (a*y^2*x^2)) :
    Tangent a x y 0 z≠0 := by
  obtain ⟨B,l,f,i,g⟩ := critical t
  let ν := B.valuation
  have e := congrArg ν d
  rw [map_mul,map_mul,map_one,mul_right_comm] at e
  have h : 1<ν (a+1)*ν (G y) := by
    by_contra! s
    exact g.not_ge (e.ge.trans (mul_le_of_le_one_left zero_le s))
  have u : x≠0 := t.ne_zero
  have k := ident ν l p (by exact mul_ne_zero (mul_ne_zero ‹_› (pow_ne_zero _ ‹_›)) (pow_ne_zero _ u))
  rw [map_mul,map_mul,map_pow,map_pow,f,one_pow,mul_one] at k
  refine drop_clash ν ⟨.inr rfl,or_iff_not_imp_left.mpr fun w => ?_,k⟩ h i g
  · have j := ident ν l r (by exact mul_ne_zero (mul_ne_zero ‹_› (pow_ne_zero _ ‹_›)) (pow_ne_zero _ u))
    rw [map_mul,map_mul,map_pow,map_pow,f,one_pow,mul_one] at j
    exact (pow_left_inj₀ zero_le zero_le (by decide : (2:ℕ)≠0)).mp
      (mul_left_cancel₀ ((_root_.map_ne_zero _).mpr m) (j.trans k.symm))

#print axioms drop_clash
#print axioms pure

end
end SigmaCrag

/- A tangent survives when the linear term has either nonzero residue or nonzero first displacement. -/

namespace SigmaCrag
noncomputable section
open scoped Classical PowerSeries
open PowerSeries
open SigmaContact (Flow output)
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K] [Algebra ℚ K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}
local notation "U" => FractionRing (PowerSeries L)
local notation "toU" => algebraMap (PowerSeries L) U
variable {b z : K} {h p : F}
open SigmaYew

lemma vertical [IsAlgClosed L] (w : Flow F D) (d : Preserved D f)
    (cx : D x=p • x) (cy : D y=h • y)
    (ca : D a=(-2*(p+h)) • a) (cb : D b=(-2*(p+h)-p) • b)
    (cz : D z=(h-p) • z) (m : p≠0) (i : f x≠0) (j : f b≠0 ∨ f a≠0) (k : f z≠0)
    (o : f ((a+1)*G x*G y-1)=0) : f (Tangent a x y b z)≠0 := by
  by_cases v : f b≠0
  · exact obstruct w d cx cy ca cb cz m i v k o
  have j := j.resolve_left v
  have b₀ := vanish w d (not_not.mp v)
  have g : f (D x)≠0 := by rw [cx,map_smul];exact smul_ne_zero m i
  have l := SigmaCrag.pure (F:=L) (K:=U) (a:=image w f a) (x:=image w f x)
    (y:=image w f y) (z:=image w f z) (free w g) (after w d o) (seen w j) (seen w k)
    (mono (i:=4) (f:=f) w cx cz ca (by norm_num;ring))
    (mono (i:=2) (f:=f) w cx cy ca (by norm_num;ring))
  intro t
  apply l
  simpa only [Tangent,G,map_add,map_pow,map_mul,map_one,b₀] using vanish w d t

lemma observe [CharZero F] (w : Flow F D) (d : ∀ z,φ z=0 → φ (D z)=0)
    (cx : D x=p • x) (cy : D y=h • y)
    (ca : D a=(-2*(p+h)) • a) (cb : D b=(-2*(p+h)-p) • b)
    (cz : D z=(h-p) • z) (m : p≠0) (i : φ x≠0) (j : φ b≠0 ∨ φ a≠0) (k : φ z≠0)
    (o : (a+1)*G x*G y=1) : φ (Tangent a x y b z)≠0 := by
  let _ : CharZero R := Algebra.charZero_of_charZero F R
  let L := AlgebraicClosure R
  let f : R →ₐ[F] L := IsScalarTower.toAlgHom F R L
  have g : ∀ u : K, (f.comp φ) u≠0 ↔ φ u≠0 := fun u => by
    simp only [AlgHom.comp_apply,ne_eq,_root_.map_eq_zero]
  exact (g _).mp (vertical w (preserved_map d f) cx cy ca cb cz m ((g _).mpr i) (j.imp (g _).mpr (g _).mpr)
    ((g _).mpr k) (by rw [o,sub_self,map_zero]))

#print axioms vertical
#print axioms observe

end
end SigmaCrag

/- The motion test needs no order bound on a nonzero residue of the linear prime. -/

namespace SigmaCrag
noncomputable section
open scoped Classical PowerSeries
open PowerSeries
open SigmaContact (Flow output)
variable {F R K L : Type} [Field F] [CommRing K] [Algebra F K] [Algebra ℚ K]
  [Field R] [Algebra F R] [Field L] [CharZero L] [Algebra F L]
variable {D : K →+ K} {φ : K →ₐ[F] R} {x y a q r : K} {s : F}
variable {f g : K →ₐ[F] L} {i j : R →ₐ[F] L}
local notation "U" => FractionRing (PowerSeries L)
local notation "toU" => algebraMap (PowerSeries L) U
variable {b z : K} {h p : F}
open SigmaYew

theorem conflict [CharZero F] [IsDomain K]
    (w : Flow F D) (d : ∀ z,φ z=0 → φ (D z)=0)
    (cx : D q=p • q) (cy : D r=h • r) (ca : D a=(-2*(p+h)) • a)
    (m : p≠0) (i : φ q≠0)
    (ia : φ a≠0 ∨ First φ a) (ix : First φ q) (iy : First φ r)
    {A Q T : F} (la : φ a=algebraMap F R A)
    (lq : φ q=algebraMap F R Q) (lr : φ r=algebraMap F R T)
    (o : φ (output a q r)=0) (u : Deeper φ q (output a q r)) : False := by
  obtain ⟨b,j,eb⟩ : ∃ b : K,(φ b≠0 ∨ φ (algebraMap F K A)≠0) ∧
      a-algebraMap F K A=b*(q-algebraMap F K Q) := by
    rcases ia with k|k
    · obtain ⟨b,g⟩ := (ix _ lq).2 _ (difference la)
      exact ⟨b,.inr (by rw [AlgHom.commutes,←la];exact k),g.trans (mul_comm _ _)⟩
    obtain ⟨b,j,eb⟩ := first_ratio ix k lq la
    exact ⟨b,.inl j,eb⟩
  obtain ⟨z,k,ez⟩ := first_ratio ix iy lq lr
  have aw := lift_rate w d ca la
  have qw := lift_rate w d cx lq
  have rw' := lift_rate w d cy lr
  have cb := quotient w (ix _ lq).1 (delta cx qw) (delta ca aw) eb
  have cz := quotient w (ix _ lq).1 (delta cx qw) (delta cy rw') ez
  have t := lift_out φ la lq lr o
  have e : φ q=φ (algebraMap F K Q) := by rw [lq,AlgHom.commutes]
  have f : φ r=φ (algebraMap F K T) := by rw [lr,AlgHom.commutes]
  exact observe w d qw rw' aw cb cz m (e ▸ i) j k t (tangent_mod e f t eb ez (u _ lq))

theorem moving [CharZero F] [IsDomain K]
    (w : Flow F D) (p : D q=q) (s₀ : s≠0) (h : D r=s • r) (e : D a=(-2*(1+s)) • a)
    (i : φ q≠0 ∨ φ r≠0)
    (ia : φ a≠0 ∨ First φ a) (ix : First φ q) (iy : First φ r)
    (o : φ (output a q r)=0)
    (u : Deeper φ q (output a q r)) (v : Deeper φ r (output a q r)) :
    ∃ t : K,φ t=0 ∧ φ (D t)≠0 := by
  by_contra! d
  obtain ⟨⟨Q,lq⟩,⟨T,lr⟩,⟨A,la⟩⟩ := residues w p s₀ h e d o
  have q' : D q=(1:F) • q := by rw [one_smul,p]
  rcases i with i|i
  · exact SigmaCrag.conflict w d q' h e one_ne_zero i ia ix iy la lq lr o u
  have c : output a r q=output a q r := by unfold output;rw [mul_right_comm]
  rw [add_comm (1:F)] at e
  exact SigmaCrag.conflict w d h q' e s₀ i ia iy ix la lr lq (c.symm ▸ o) (c.symm ▸ v)

#print axioms conflict
#print axioms moving

end
end SigmaCrag

/- A prime with zero image is already a uniformizer, regardless of its size. -/

namespace SigmaCrag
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
open SigmaSkerry (orders)
open SigmaYew (difference)

lemma relation {F R K : Type} [Field F] [CommRing K] [Algebra F K] [Algebra ℚ K]
    [Field R] [Algebra F R] {D : K →+ K} {φ : K →ₐ[F] R} {a q r : K} {s : F}
    {width : ℕ} [CharZero F] [IsDomain K]
    (w : Flow F D) (ch : ∀ x y : K,x∣y ∨ y∣x) (uv : ∀ x,φ x≠0 → IsUnit x)
    (p : D q=q) (s₀ : s≠0) (s₁ : 1+s≠0) (h : D r=s • r) (e : D a=(-2*(1+s)) • a)
    (i : φ q≠0 ∨ φ r≠0)
    (ia : φ a≠0 ∨ First φ a) (ix : First φ q) (iy : First φ r)
    (o : φ (output a q r)=0) (l : φ (D (output a q r))=0)
    (u : Deeper φ q (output a q r)) (v : Deeper φ r (output a q r))
    (g : ∀ b∈SigmaContact.box F a q r (SigmaEstuary.degree width),b≠0 → ∀ t,φ t=0 → ¬t^(SigmaEstuary.limit width)∣b) :
    ¬LinearIndependent F (SigmaContact.powers a q r (SigmaEstuary.degree width)) := by
  let _ : CharZero R := Algebra.charZero_of_charZero F R
  obtain ⟨t,z,m⟩ := SigmaCrag.moving w p s₀ h e i ia ix iy o u v
  apply SigmaEstuary.wide_dependence (width:=width) w s₁ e p h o l _ z m
  intro b b₀ n
  exact SigmaEcho.divide (fun _ k => SigmaEcho.generator w ch uv m k) _ (g _ b₀ n t z)

lemma shallow [Algebra F (localRing H y)] {R : Type} [Field R] [Algebra F R]
    (p : ∀ᶠ i in u,(y i).Prime) (b : ∀ᶠ i in u,(a i).Prime)
    {φ : localRing H y →ₐ[F] R} (e : ∀ z,φ z=0 ↔ Vanishes u y z.val)
    {A : localRing H y} (a₀ : A.val=N u a) :
    φ A≠0 ∨ First φ A := by
  apply or_iff_not_imp_left.mpr
  intro c
  have k := not_not.mp c
  have n : N u a ≠ 0 := prime_nz b
  have h : N u a=N u y := by
    by_cases i : ∀ᶠ j in u,a j=y j
    · exact N_eq i
    have d : ∀ᶠ j in u,(y j).Coprime (a j) :=
      ((p.and b).and (Ultrafilter.eventually_not.mpr i)).mono fun _ w =>
        (Nat.coprime_primes w.1.1 w.1.2).mpr (Ne.symm w.2)
    have m : (N u a)⁻¹∈place u y := nat_inverse d (b.mono fun _ r => r.pos)
    have o : N u a/N u y∈place u y := a₀ ▸ (e _).mp k
    exact False.elim (no_inverse p (by
      have w := mul_mem m o
      rwa [←mul_div_assoc,inv_mul_cancel₀ n,one_div] at w))
  intro t d
  have z : t=0 := (map_eq_zero_iff _ (algebraMap F R).injective).mp (d.symm.trans k)
  rw [z,map_zero,sub_zero]
  have j : N u y ≠ 0 := prime_nz p
  have i : A≠0 := fun f => n (a₀.symm.trans (congrArg Subtype.val f))
  refine ⟨i,fun Z u₀ => divides i (low_ratio p ?_ ((e _).mp k) ((e _).mp u₀))⟩
  rw [a₀,h,pow_two,←div_div,div_self j,one_div]
  exact no_inverse p

#print axioms relation
#print axioms shallow

end
end SigmaCrag

/- Only the two squared primes need exponent less than two for the algebraic dependence bound. -/

namespace SigmaCrag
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
open SigmaSkerry (orders)
open SigmaYew (difference)

theorem dependence (l : Tendsto M u atTop) (g : SigmaEstuary.Packet 8 u M a q r y)
    (mq : ∀ᶠ i in u,M i≤ q i) (mr : ∀ᶠ i in u,M i≤ r i)
    (pa : ∀ᶠ i in u,(a i).Prime) (gq : Price l (N u q)) (gr : Price l (N u r))
    (cq : level M (N u q)<2) (cr : level M (N u r)<2)
    (n : x≠0) (o : square u a q r y)
    (m : Motion H D x a q r y) (le : F≤ Base l) (sub : F≤ H) (s : x∈F)
    (d : Operates F (localRing H y) D) :
    ¬LinearIndependent F (powers (N u a) (N u q) (N u r) (SigmaEstuary.degree 8)) := by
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
  have g₀ := shallow g.py pa e (A:=A) rfl
  have g₁ := orders l g.py g.high mq gq cq le i e (A:=Q) rfl v
  have g₂ := orders l g.py g.high mr gr cr le i e (A:=R) rfl v
  apply SigmaSkerry.transfer i (A:=A) (Q:=Q) (R:=R) rfl rfl rfl
  refine relation (width:=8) (φ:=φ) (s:=S) f (chain g.py)
    (fun w h => unit g.py w (mt (e w).mpr h)) ?_ ?_ ?_ ?_ ?_ ?_
    g₀ g₁.1 g₂.1 ((e _).mpr m.out) ((e _).mpr m.der) g₁.2 g₂.2 ?_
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
    exact SigmaEstuary.no_power (width:=8) g.py g.high inf_le_right n (SigmaEstuary.box_height l le i
      g.ba g.bq g.br
      (A:=A) (Q:=Q) (R:=R) rfl rfl rfl hw) ((e t).mp ht)

#print axioms dependence

end
end SigmaCrag

/- A full unit saved by ruling out positive excess over the second coordinate's size minus one. -/

namespace SigmaCrag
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
open SigmaCape (Price)

lemma sharp (cheap : ∀ δ : ℝ,level M z<1+δ →
      ¬ Credit l (adjoin ℚ (insert z (F : Set (U u)))) x δ) (b : Price l x) (d : Price l z) (v : T z=0) (e : T x=x)
    (m : w≠0) (i : IsAlgebraic (adjoin F {x,z}) w) (a : T w/w∈small (rate_top l))
    (h : T w/w≠0) : level M (T w/w) ≤ level M x + level M z - 1 := by
  by_contra! t
  obtain ⟨ε,p,g⟩ : ∃ ε : ℝ,0<ε ∧ level M x+level M z-1+3*ε < level M (T w/w) :=
    ⟨(level M (T w/w)-level M x-level M z+1)/4,by linarith,by linarith⟩
  have r := d.large
  have j : Credit l (adjoin ℚ (insert z (F : Set (U u)))) x (level M z-1+2*ε) := by
    refine ⟨b.small,b.nz,by linarith,rational T,based v,e,
      SigmaAzalea.earn b.nz m h e (SigmaQuota.enters _ _) (entry (F:=F) (x:=x) (z:=z) i) ?_⟩
    filter_upwards [(SigmaChestnut.limit (l:=l) a h).eventually (Ioi_mem_nhds g),
        (rate_top l).eventually (eventually_gt_atTop 0),b.fee ε p] with j y t w₀
    have k := (lt_div_iff₀ t).mp y
    change _ ≤ log (((T w/w).rep j):ℝ) - cost (x.rep j)
    linarith only [w₀,k]
  exact cheap _ (by linarith) j

lemma less {y : U u} (cheap : ∀ δ : ℝ,level M z<1+δ →
      ¬ Credit l (adjoin ℚ (insert z (F : Set (U u)))) x δ) (c : Price l w) (b : Price l x)
    (d : Price l z) (p : T z=0) (e : T x=x)
    (i : IsAlgebraic (adjoin F {x,z}) w) (a : T w/w∈small (rate_top l))
    (n : y≠0) (g : 5≤ level M y) (k : 2*(level M x+level M z-1)< level M y) :
    value M (T w/w)^2 < value M y := by
  by_cases u : T w/w = 0
  · rw [u,SigmaChestnut.zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact zero_lt_one.trans (high n g)
  rw [← NNReal.coe_lt_coe,NNReal.coe_pow,SigmaChestnut.eval _ n,SigmaChestnut.eval _ u,
    pow_two,← Real.exp_add,Real.exp_lt_exp]
  linarith only [k,sharp cheap b d p e c.nz i a u]

#print axioms sharp
#print axioms less

end
end SigmaCrag

/- Only charge a derivative once the first coordinate is known to be algebraic in the other two. -/

namespace SigmaCrag
noncomputable section
open scoped Classical
open SigmaMagnolia
open IntermediateField SigmaContact
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a q r x z : L} {s : F} {D : L →+ L} {T : Derivation F L L}
variable {S : Set L} {B : IntermediateField F L}
variable {w : Flow F D}
open SigmaHemlock AlgebraicIndependent
variable {R Γ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ]
variable {ψ : closure w S →+* R} {ν : Valuation (closure w S) Γ} {X : closure w S}
variable [Algebra F R] {φ : ringOf w S →ₐ[F] R} {A Q P : ringOf w S}
variable [CharZero L] [CharZero F] [CharZero R]
theorem obstruction (g : Directions F L) (u : Weights F D S)
    (l : 2 ≤ (matroid F L).eRk S) (b : (matroid F L).eRk S < 3)
    (k : IsAlgebraic (adjoin F {Q.val,P.val}) A.val → Cost ν X) (i : S={A.val,Q.val,P.val})
    (s₂ : ν 2=1) (s₃ : ν 3=1) (p : 1 < ν X)
    (x : X.val=source A.val Q.val P.val)
    (a₀ : D A.val=(-2*(1+s)) • A.val) (q₀ : D Q.val=Q.val)
    (s₀ : s ≠ 0) (r₀ : D P.val=s • P.val)
    (z : Transcendental F (φ (source A Q P)) ∨ Transcendental F (φ Q))
    (o : φ (output A Q P)=0) (d : φ (primary (w:=w) u (output A Q P))=0)
    (m : output A Q P ≠ 0) : False := by
  have j : image φ X=φ A*(φ Q*φ P)^2 := by
    change φ (embed w S X)=_
    rw [show embed w S X=source A Q P from Subtype.ext x,source,map_mul,map_pow,map_mul]
  have r := after o
  rw [← mul_assoc] at r
  have h : Tangent (image φ) A.val Q.val P.val (first (φ A)) (second (φ Q)) (second (φ P)) := by
    apply tangent u o
    intro T h
    let _ : Algebra ℚ (ringOf w S) :=
      ((algebraMap F (ringOf w S)).comp (algebraMap ℚ F)).toAlgebra
    have f : Flow F (primary (w:=w) u) := restrict w (fun _ t => u.flow t)
    have t : Flow F (induced u h) := restrict (asFlow T) (fun _ v => h.flow u v)
    apply SigmaSycamore.consequence f t (Subtype.ext q₀) s₀
      (Subtype.ext r₀) (Subtype.ext a₀) z o d m
    apply SigmaSycamore.sparse (ringOf w S).val (fun _ _ e => Subtype.ext e) b
    intro y
    exact isAlgebraic_algebraMap (⟨_,inside y.property⟩ : adjoin F S)
  have n : first (φ A) ≠ 0 := by
    apply div_ne_zero
    · intro t
      rw [t,zero_mul] at j
      have e := (image φ).injective (j.trans (map_zero _).symm)
      rw [e,map_zero] at p
      exact (not_lt_of_ge zero_le_one) p
    intro t
    rw [t,zero_mul,zero_mul] at r
    exact zero_ne_one r
  exact impossible g u l (k (h.algebraic g u i n)) i h s₂ s₃ r j p

#print axioms obstruction

end
end SigmaCrag

/- Transport the third coordinate through algebraic closures and recover the whole input from a pair. -/

namespace SigmaCrag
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
open SigmaCape (Price)
open SigmaTables (constants constantField initial)
open SigmaDune (base)
open SigmaQuota (lower enters)
variable {V : ℕ → ℕ}

lemma within (f : F≤ Base l) (z₀ : z∈H) (t : constantField l≤ H) :
    adjoin ℚ (insert z (F : Set (U u)))≤ H := by
  apply adjoin_le_iff.mpr
  rintro w (rfl|p)
  · exact z₀
  exact t (initial l (f p))

lemma pass (c : H.acl=H) (f : F≤ Base l) (t : constantField l≤ H)
    (i : IsAlgebraic (adjoin F {x,z}) w) (x₀ : x∈H) (z₀ : z∈H) : w∈H :=
  SigmaDune.line_le c (within f z₀ t) x₀ (entry i)

lemma readout (f : F≤ Base l) (i : IsAlgebraic (adjoin F {x,z}) w)
    (h : {w,x,z}=({s, N u q,N u r} : Set (U u))) (e : N u V=source s (N u q) (N u r)) :
    IsAlgebraic (adjoin (constants l) {z,x}) (N u V) := by
  let H := adjoin ℚ ((constantField l:Set (U u)) ∪ {z,x})
  have d : constantField l≤ H.acl := fun _ j => le_acl H (subset_adjoin _ _ (Or.inl j))
  have b : z∈H.acl := le_acl H (subset_adjoin _ _ (Or.inr (Or.inl rfl)))
  have a : x∈H.acl := le_acl H (subset_adjoin _ _ (Or.inr (Or.inr rfl)))
  have m : ∀ y ∈ ({s,N u q,N u r} : Set (U u)),y∈H.acl := by
    rw [←h]
    rintro y (rfl|rfl|rfl)
    · exact pass (acl_acl _) f d i a b
    · exact a
    exact b
  apply (SigmaBracketBound.base_iff (K:=constantField l)).mpr
  apply mem_acl.mp
  rw [e,source]
  exact mul_mem (m _ (Or.inl rfl)) (pow_mem (mul_mem (m _ (Or.inr (Or.inl rfl)))
    (m _ (Or.inr (Or.inr rfl)))) _)

lemma fresh (f : F≤ Base l) (i : IsAlgebraic (adjoin F {N u q,N u r}) (N u a))
    (e : N u V=source (N u a) (N u q) (N u r)) (g : N u V∉base l q) :
    N u r∉constants l := by
  intro h
  have b : N u q∈base l q := enters _ _
  have c : constantField l≤ base l q := lower _ _
  have d : N u r∈base l q := c h
  apply g
  rw [e,source]
  exact mul_mem (pass (acl_acl _) f c i b d) (pow_mem (mul_mem b d) _)

#print axioms within
#print axioms pass
#print axioms readout
#print axioms fresh

end
end SigmaCrag

/- If both squared primes are below the three-halves cutoff every generating pair admits the sharper cost estimate. -/

namespace SigmaCrag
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
open SigmaCape (Price)
open SigmaTables (constants constantField initial)
open SigmaDune (base)
open SigmaQuota (lower enters)
variable {V : ℕ → ℕ}
open SigmaRoadstead (Clean)
open SigmaCape (account)

lemma pick (g : Clean l V a q r) (f : F≤ Base l)
    (i : IsAlgebraic (adjoin F {N u q,N u r}) (N u a))
    (hq : level M (N u q)<3/2) (hr : level M (N u r)<3/2)
    (j : z∈({N u a,N u q,N u r} : Set (U u))) :
    ∃ Z : ℕ → ℕ,z=N u Z ∧ (∀ᶠ i in u,M i≤ Z i ∧ Z i< M i^6) ∧
      (z≠N u a → N u Z∉constants l ∧ N u V∉base l Z) := by
  rcases j with h|h|h
  · exact ⟨_,h,g.pa,fun n => (n h).elim⟩
  · refine ⟨_,h,g.pq,fun _ => ⟨?_,g.sq hq⟩⟩
    apply fresh (q:=r) (a:=a) f _ _ (g.sr hr)
    · rwa [show ({N u r,N u q} : Set (U u))={N u q,N u r} from Set.pair_comm ..]
    rw [source,mul_comm (N u r),←source]
    exact g.eq
  exact ⟨_,h,g.pr,fun _ => ⟨fresh f i g.eq (g.sq hq),g.sr hr⟩⟩

lemma discount (g : Clean l V a q r) (f : F≤ Base l)
    (i : IsAlgebraic (adjoin F {N u q,N u r}) (N u a))
    (hq : level M (N u q)<3/2) (hr : level M (N u r)<3/2)
    (j : IsAlgebraic (adjoin F {x,z}) w)
    (h : {w,x,z}=({N u a,N u q,N u r} : Set (U u))) (n : x≠z) :
    ∀ δ : ℝ,level M z<1+δ → ¬ Credit l (adjoin ℚ (insert z (F : Set (U u)))) x δ := by
  obtain ⟨Z,rfl,bz,tz⟩ := pick g f i hq hr (z:=z) (by rw [←h];simp)
  obtain ⟨X,rfl,bx,tx⟩ := pick g f i hq hr (z:=x) (by rw [←h];simp)
  have b := readout f j h g.eq
  have d : SigmaTables.Broad u M (SigmaTables.input Z X) ∧
      AlgebraicIndependent (constants l) (SigmaGenericPair.pair u Z X) := by
    by_cases e : N u Z=N u a
    · have c := tx (fun v => n (v.trans e.symm))
      exact SigmaInletWide.right g.broad b c.1 c.2
    exact SigmaInletWide.left g.broad b (tz e).1 (tz e).2
  intro δ p
  exact SigmaBasin.closed_of bz bx p d.1 d.2 (within f (enters _ _) (lower _ _))

#print axioms pick
#print axioms discount

end
end SigmaCrag

/- Combine the coarse and sharp logarithmic derivative bounds for all three choices of differentiated coordinate. -/

namespace SigmaCrag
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
variable {V : ℕ → ℕ}
open SigmaRoadstead (Clean)
open SigmaCape (Price account placeAt integers)

theorem cost_bound (f : F≤ Base l) (b : ∀ z∈S,Price l z)
    (n : X.val ≠ 0) (g : 5≤ level M X.val)
    (t : Clean l V a q r) (e₀ : X.val=N u V)
    (h₀ : S={N u a,N u q,N u r}) (j₀ : IsAlgebraic (adjoin F {N u q,N u r}) (N u a)) :
    SigmaMagnolia.Cost (placeAt W f b) X := by
  intro w x z e j T tq tr c v
  have i : c.val ∈ small (rate_top l) :=
    generated (f.trans (little_le _)) (fun z h => (b z h).small) c.property.1
  have ca : Price l w := b w (by rw [e];simp)
  have cq : Price l x := b x (by rw [e];simp)
  have cr : Price l z := b z (by rw [e];simp)
  change value M c.val^2 < value M X.val
  rw [v] at i ⊢
  have ne : x ≠ z := by
    intro eq
    rw [← eq,tq] at tr
    exact cq.nz tr
  have ax : x∈S := by rw [e];simp
  have az : z∈S := by rw [e];simp
  have pa := SigmaRoadstead.prime_price l t.pa
  have pq := SigmaRoadstead.prime_price l t.pq
  have pr := SigmaRoadstead.prime_price l t.pr
  rw [h₀] at ax az
  by_cases low : level M (N u a)<2
  · apply SigmaCape.less (l:=l) (F:=F) (T:=T) f ca cq cr tr tq j i n g
    rw [e₀,t.eq,account pa pq pr]
    rcases ax with p|p|p <;> rcases az with k|k|k <;> rw [p,k] at ne ⊢ <;>
      first | exact (ne rfl).elim | linarith only [low,pa.large,pq.large,pr.large]
  have vq : level M (N u q)<3/2 := by linarith only [low,t.sum,pr.large]
  have vr : level M (N u r)<3/2 := by linarith only [low,t.sum,pq.large]
  have cheap := discount t f j₀ vq vr j (e.symm.trans h₀) ne
  apply less (l:=l) (F:=F) (T:=T) cheap ca cq cr tr tq j i n g
  rw [e₀,t.eq,account pa pq pr]
  rcases ax with p|p|p <;> rcases az with k|k|k <;> rw [p,k] at ne ⊢ <;>
    first | exact (ne rfl).elim | linarith only [t.sum,pa.large,pq.large,pr.large]

#print axioms cost_bound

end
end SigmaCrag

/- The residue tangent obstruction in the full range below seventh-power growth. -/

namespace SigmaCrag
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
open SigmaCape (Price account integers)
open SigmaRoadstead (Clean)
variable {V : ℕ → ℕ}

theorem excluded {d₀ : ℕ} (f : F≤ Base l) (b : ∀ z∈S,Price l z)
    (u₀ : Weights F δ S) (i : S={A.val,Q.val,P.val})
    (c₀ : Clean l V a q r) (za : A.val=N u a) (zq : Q.val=N u q) (zr : P.val=N u r)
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
  have k : IsAlgebraic (adjoin F {Q.val,P.val}) A.val → SigmaMagnolia.Cost (SigmaCape.placeAt W f b) X := by
    rw [za,zq,zr]
    intro j
    refine cost_bound f b n y c₀ ?_ ?_ j
    · rw [x₀,za,zq,zr,← c₀.eq]
    rw [i,za,zq,zr]
  obtain ⟨s₂,s₃⟩ := integers W f b
  apply obstruction (directions F) u₀ _ _ k i s₂ s₃ (high n y)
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
end SigmaCrag

/- Lift the cost obstruction through the common residue site. -/

namespace SigmaCrag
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
open SigmaCape (Price residue_trans)
open SigmaRoadstead (Clean)
variable {X₀ : ℕ → ℕ}

theorem site {d₀ : ℕ} (g : Site l φ V) (W : Flow F δ)
    (e : ∀ t : localRing H y,(V t).val=δ t.val) (f : F≤ H)
    (a₀ : δ A.val=(-2*(1+σ)) • A.val) (q₀ : δ Q.val=Q.val)
    (s₀ : σ ≠ 0) (r₀ : δ P.val=σ • P.val)
    (i : AlgebraicIndependent F (pair (source A.val Q.val P.val) Q.val))
    (j : ¬LinearIndependent F (powers A.val Q.val P.val d₀))
    (b : ∀ z∈({A.val,Q.val,P.val} : Set (U u)),Price l z)
    (t : Clean l X₀ a q r) (za : A.val=N u a) (zq : Q.val=N u q) (zr : P.val=N u r)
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
  apply excluded (φ:=φ.comp J) (A:=A') (Q:=Q') (P:=P') (X:=x₀)
    g.coeff b u₀ rfl t za zq zr i j rfl a₀ q₀ s₀ r₀
  · exact z
  · exact (g.ker _).mpr o
  · exact (g.ker _).mpr d
  · exact fun k => m (congrArg Subtype.val k)

#print axioms site

end
end SigmaCrag

/- Exclude independence in a moving split by the prime first-coordinate order and the sharpened bound. -/

namespace SigmaCrag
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
open SigmaRoadstead (Clean prime_price)
variable {V : ℕ → ℕ}

theorem exclude_motion (l : Tendsto M u atTop) (g : SigmaEstuary.Packet 8 u M a q r y)
    (pa : ∀ᶠ i in u,(a i).Prime) (t : Clean l V a q r)
    (n : x≠0) (o : square u a q r y)
    (m : Motion H D x a q r y) (le : F≤ Base l) (sub : F≤ H) (s : x∈F)
    (d : Operates F (localRing H y) D)
    (p : AlgebraicIndependent F (pair (source (N u a) (N u q) (N u r)) (N u q))) : False := by
  have mq := t.pq.mono fun _ h => h.1
  have mr := t.pr.mono fun _ h => h.1
  have ga := prime_price l t.pa
  have gq := prime_price l t.pq
  have gr := prime_price l t.pr
  have cq := t.cq
  have cr := t.cr
  let K := localRing H y
  have incl : ∀ t : F,F.subtype t∈K := fun t => ⟨sub t.property,SigmaEcho.pass l g.py g.high (le t.property)⟩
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
  have g₀ := shallow g.py pa e (A:=A) rfl
  have g₁ := SigmaSkerry.orders l g.py g.high mq gq cq le i e (A:=Q) rfl v
  have g₂ := SigmaSkerry.orders l g.py g.high mr gr cr le i e (A:=R) rfl v
  have j : D (N u a)=(-2*(1+S)) • N u a := by
    rw [Algebra.smul_def]
    change D _=F.subtype (-2*(1+S))*_
    simpa only [map_mul,map_neg,map_ofNat,map_add,map_one] using! m.da
  have n₀ : S≠0 := fun h => n (congrArg Subtype.val h)
  have h : Site l φ d.op := by
    refine ⟨g.py,g.high,le,i,e,f,?_⟩
    refine moving (φ:=φ) (s:=S) f ?_ n₀ ?_ ?_ ?_
      g₀ g₁.1 g₂.1 ((e _).mpr m.out) g₁.2 g₂.2
    · exact Subtype.ext m.dq
    · rw [Algebra.smul_def]
      exact Subtype.ext m.dr
    · rw [Algebra.smul_def]
      exact Subtype.ext j
    · exact (either g.py g.pq g.pr g.dis).imp (fun h => mt (e Q).mp h) (fun h => mt (e R).mp h)
  have q₂ : Short l 2 (N u q) := (SigmaSkerry.short gq).mono cq.le
  have primary : Short l 10 (source (N u a) (N u q) (N u r)) := by
    apply Short.mono ((SigmaSkerry.short ga).mul
      (((SigmaSkerry.short gq).mul (SigmaSkerry.short gr)).pow 2))
    push_cast
    linarith only [t.sum]
  apply site h (A:=A) (Q:=Q) (P:=R) (σ:=S) (SigmaMyrtle.flow d) (fun _ => rfl) sub
    j m.dq n₀ m.dr p (dependence l g mq mr pa gq gr cq cr n o m le sub s d) _
    t rfl rfl rfl primary q₂ m.out m.der
  · exact SigmaJasmine.nonzero (((l.eventually (eventually_gt_atTop 0)).and g.lower).mono
      fun _ u => u.1.trans_le u.2)
  · rintro z (rfl|rfl|rfl)
    · exact ga
    · exact gq
    · exact gr

#print axioms exclude_motion

end
end SigmaCrag

/- Dependence for every moving split at the enlarged scale. -/

namespace SigmaCrag
noncomputable section
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open SigmaBracketBound (baseField)

theorem universal : SigmaBreakwater.Universal := by
  intro u M a q r y V x H F D l g pa t n o m le sub s d j
  let _ : Algebra F (baseField l) :=
    (F.subtype.codRestrict (baseField l) (fun x => le x.property)).toAlgebra
  have : IsScalarTower F (baseField l) (U u) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact exclude_motion l g pa t n o m le sub s d
    (j.restrictScalars (algebraMap F (baseField l)).injective)

#print axioms universal

end
end SigmaCrag

/- A nonterminating allowed orbit eventually grows faster than each fixed power of exponent below seven. -/

namespace SigmaCrag
noncomputable section
open Filter
open scoped Classical
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open SigmaVojta.Orbit (Chain)
open SigmaCondor (Admissible Unitary orbit)
variable {x : ℕ → ℕ} {n d : ℕ}

theorem above (s : Chain x) (p : 0< d) :
    ∃ T : ℕ,∀ j≥ T,j^(7*d-1)< x j^d :=
  by
    by_contra! g
    exact SigmaRoadstead.impossible (fun b h t => SigmaBreakwater.dependent universal b h t) s p g

theorem seventh (h : 1< n) (w : Unitary n) :
    (∃ i : ℕ,Squarefree (orbit n i)) ∨
    (∀ d : ℕ,0< d → ∃ T : ℕ,∀ j≥ T,j^(7*d-1)< orbit n j^d) :=
  by
    apply or_iff_not_imp_left.mpr
    intro z
    push Not at z
    exact fun d => above (d:=d) (SigmaCondor.chain h w z)

def Returns (x : ℕ → ℕ) := ∃ d : ℕ,0< d ∧ ∀ L : ℕ,∃ j≥ L,x j^d≤ j^(7*d-1)

theorem returns_iff (s : Admissible x) : Returns x ↔ ∃ i,Squarefree (x i) := by
  constructor
  · rintro ⟨d,k,c⟩
    by_contra! z
    obtain ⟨T,t⟩ := above (SigmaCondor.proper s fun i p => z i p.squarefree) k
    obtain ⟨j,g,b⟩ := c T
    exact (t j g).not_ge b
  intro t
  obtain ⟨i,g⟩ := SigmaCondor.prime s t
  refine ⟨1,one_pos,?_⟩
  intro L
  let j := max L (max i (x i))
  refine ⟨j,le_max_left _ _,?_⟩
  rw [SigmaCondor.fixed s g j ((le_max_left _ _).trans (le_max_right _ _)),pow_one]
  exact ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_self_pow (by decide) _)

theorem target_iff_returns :
    (∀ n : ℕ,1< n →
      (∀ i a b : ℕ,(fun m : ℕ => σ 1 m - 1)^[i] n=a*b → a.Coprime b →
        a%12∈({0,1,4,9} : Finset ℕ)) →
      ∃ i : ℕ,Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ↔
    (∀ x : ℕ → ℕ,1< x 0 → (∀ i,x (i+1)+1=σ 1 (x i)) →
      (∀ i a b : ℕ,x i=a*b → a.Coprime b → a%12∈({0,1,4,9} : Finset ℕ)) →
      ∃ d : ℕ,0< d ∧ ∀ L : ℕ,∃ j≥ L,x j^d≤ j^(7*d-1)) := by
  rw [SigmaCondor.criterion (P:=Returns) returns_iff]
  exact ⟨fun h x a c e => h x ⟨a,c,e⟩,fun h x t => h x t.1 t.2.1 t.2.2⟩

#print axioms above
#print axioms seventh
#print axioms returns_iff
#print axioms target_iff_returns

end
end SigmaCrag
