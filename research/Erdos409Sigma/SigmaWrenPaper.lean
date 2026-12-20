import SigmaYewPaper
import SigmaEchoDetect
import SigmaEchoUniform
import SigmaQuotaCell
import SigmaQuotaAlternative

/-! A uniform polynomial equation for an unpaid normalized split. -/

/-! A nonzero input of logarithmic size at most 1.001 cannot be divisible twice. -/

namespace SigmaWren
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

lemma once (p : ∀ᶠ i in u,(y i).Prime) (b : ∀ᶠ i in u,M i≤ y i)
    (n : x≠0) (h : Short l (1001/1000) x) : x/N u y^2∉place u y := by
  intro t
  have a := price p n 2 t
  have d := h.height (1/2) (by norm_num)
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
  linarith only [e,g,v,j,f]

#print axioms once
end
end SigmaWren

/-! Every congruence to a coefficient is simple at the output prime. -/

namespace SigmaWren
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

lemma gap (l : Tendsto M u atTop) (p : ∀ᶠ i in u,(y i).Prime)
    (m : ∀ᶠ i in u,M i≤ y i) (h : ∀ᶠ i in u,M i≤ a i)
    (g : band u M a) (e : x∈Base l) :
    N u a-x≠0 ∧ (N u a-x)/N u y^2∉place u y := by
  have n := sub_ne_zero.mpr (show N u a≠x from fun z => above l h (z.symm ▸ e))
  refine ⟨n,once (l:=l) p m n ?_⟩
  rw [sub_eq_add_neg]
  exact (g.short l).add ((constant (neg_mem e)).mono (by norm_num))

lemma invert (p : ∀ᶠ i in u,(y i).Prime) (e : x/N u y^2∉place u y)
    (v : Vanishes u y x) :
    (x/N u y)⁻¹∈place u y := by
  have m : ¬Vanishes u y (x/N u y) := by
    unfold Vanishes
    rw [div_div,←pow_two]
    exact e
  exact ((local_unit p v).mp m).2.2

#print axioms gap
#print axioms invert
end
end SigmaWren

/-! A value of order one divides every zero, and a double zero has vanishing quotient. -/

namespace SigmaWren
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

lemma low_ratio (p : ∀ᶠ i in u,(y i).Prime) (e : x/N u y^2∉place u y)
    (v : Vanishes u y x) (j : Vanishes u y z) : z/x∈place u y := by
  have k := mul_mem (show z/N u y∈place u y from j) (invert p e v)
  rw [←div_eq_mul_inv,div_div_div_cancel_right₀ (show N u y≠0 from prime_nz p)] at k
  exact k

lemma high_ratio (p : ∀ᶠ i in u,(y i).Prime) (e : x/N u y^2∉place u y)
    (v : Vanishes u y x) (j : z/N u y^2∈place u y)
    (n : x≠0) (f : z=x*w) : Vanishes u y w := by
  have k := mul_mem j (invert p e v)
  have m := prime_nz p
  rw [f,show x*w/N u y^2*(x/N u y)⁻¹=w/N u y by field_simp] at k
  exact k

#print axioms low_ratio
#print axioms high_ratio
end
end SigmaWren

/-! All three short inputs generate the residue ideal whenever they match a coefficient. -/

namespace SigmaWren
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

lemma orders [Algebra F (localRing H y)] {R : Type} [Field R] [Algebra F R]
    (l : Tendsto M u atTop) (p : ∀ᶠ i in u,(y i).Prime)
    (m : ∀ᶠ i in u,M i≤ y i) (h : ∀ᶠ i in u,M i≤ a i)
    (g : band u M a) (le : F≤ Base l)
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
    exact gap l p m h g (le t.property)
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

#print axioms orders
end
end SigmaWren

/-! The same polynomial relation holds in the ambient ultrafield. -/

namespace SigmaWren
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

lemma transfer [Algebra F K] (i : ∀ t : F,(algebraMap F K t).val=t.val)
    {A Q R : K} (u₁ : A.val=N u a) (u₂ : Q.val=N u q) (u₃ : R.val=N u r)
    (h : ¬LinearIndependent F (powers A Q R 72)) :
    ¬LinearIndependent F (powers (N u a) (N u q) (N u r) 72) := by
  let f : K →ₗ[F] U u := {
    toFun := K.subtype
    map_add' := fun _ _ => rfl
    map_smul' := by
      intro t v
      simp only [Algebra.smul_def,RingHom.id_apply,Subring.subtype_apply,Subring.coe_mul,i]
      rfl }
  have e : f ∘ powers A Q R 72=powers (N u a) (N u q) (N u r) 72 := by
    funext j
    change (powers A Q R 72 j).val=_
    rw [←u₁,←u₂,←u₃]
    rfl
  intro g
  exact h (LinearIndependent.of_comp f (e.symm ▸ g))

#print axioms transfer
end
end SigmaWren

/-! A balanced split with a stable small coefficient field satisfies an equation of degree at most 72 in each entry. -/

namespace SigmaWren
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

def square (u : Ultrafilter ℕ) (a q r y : ℕ → ℕ) :=
  output (N u a) (N u q) (N u r)/N u y^2∈place u y

theorem dependence (l : Tendsto M u atTop) (g : Data u M a q r y)
    (mq : ∀ᶠ i in u,M i≤ q i) (mr : ∀ᶠ i in u,M i≤ r i)
    (n : x≠0) (o : square u a q r y)
    (m : Motion H D x a q r y) (le : F≤ Base l) (sub : F≤ H) (s : x∈F)
    (d : Operates F (localRing H y) D) :
    ¬LinearIndependent F (powers (N u a) (N u q) (N u r) 72) := by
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
  apply transfer i (A:=A) (Q:=Q) (R:=R) rfl rfl rfl
  refine SigmaYew.relation (φ:=φ) (s:=S) f (chain g.py)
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
    exact no_power g.py g.high inf_le_right n (box_height l le i g.ba g.bq g.br
      (A:=A) (Q:=Q) (R:=R) rfl rfl rfl hw) ((e t).mp ht)

#print axioms square
#print axioms dependence
end
end SigmaWren

/-! The double zero and lower size bounds pass to the combined sample. -/

namespace SigmaWren
noncomputable section
open SigmaEcho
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
variable {u v : Ultrafilter ℕ} {M : ℕ → ℕ} {A : Type}
variable {D : ℕ → Derivation ℚ (U u) (U u)} {x z : ℕ → U u} {q r a y b : ℕ → ℕ → ℕ}
variable {w t : U (together v u)} {H : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}
open SigmaContact (Cube)

lemma mix (e : ∀ᶠ i in v,square u (a i) (q i) (r i) (y i)) :
    square (together v u) (join a) (join q) (join r) (join y) := by
  unfold square
  rw [←equation,←number,div_eq_mul_inv,←map_pow,←quotient,←map_mul,integral]
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.inv_apply,←div_eq_mul_inv]
  exact e

lemma lower (e : ∀ᶠ i in v,∀ᶠ j in u,M j≤ q i j) :
    ∀ᶠ j in together v u,repeated M j≤ join q j := by
  apply often.mpr
  simpa only [repeated,joined] using e

#print axioms mix
#print axioms lower
end
end SigmaWren

/-! Descend exact finite linear equations by splitting the coefficients. -/

namespace SigmaWren
noncomputable section
open SigmaEcho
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
variable {u v : Ultrafilter ℕ} {M : ℕ → ℕ} {A : Type}
variable {D : ℕ → Derivation ℚ (U u) (U u)} {x z : ℕ → U u} {q r a y b : ℕ → ℕ → ℕ}
variable {w t : U (together v u)} {H : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}
open SigmaContact (Cube)

variable {ι : Type} [Fintype ι]

def Equation (M : ℕ → ℕ) (C ε : ℝ) (H : Subfield (U u)) (p : ι → U u) :=
  ∃ c : ι → U u, (∃ j,c j≠0) ∧ (∑ j,c j*p j)=0 ∧
    ∀ j,c j∈H ∧ Low u M (C*ε) (c j)

lemma descend (c : ι → U (together v u)) (p : ι → ℕ → U u)
    (e : (∑ j,c j*combine v u (p j))=0) :
    ∀ᶠ i in v,(∑ j,split (c j) i*p j i)=0 := by
  let f : ι → ℕ → U u := fun j => split (c j)*p j
  have h : combine v u (∑ j,f j)=combine v u 0 := by
    simp only [map_sum,f,map_mul,all,map_zero]
    exact e
  simpa only [Finset.sum_apply,f,Pi.mul_apply,Pi.zero_apply] using compare.mp h

lemma Equation.mono {C B ε : ℝ} {H : Subfield (U u)} {p : ι → U u}
    (h : Equation M C ε H p) (e : C≤ B) (b : 0≤ε) : Equation M B ε H p := by
  obtain ⟨c,j,w,t⟩ := h
  refine ⟨c,j,w,fun a => ⟨(t a).1,(show ∀ᶠ i in u,height ((c a).rep i)≤ C*ε*rate M i from (t a).2).mono fun i k => k.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e b)
    (Real.log_natCast_nonneg _)

#print axioms Equation
#print axioms descend
#print axioms Equation.mono
end
end SigmaWren

/-! One finite dependence gives a single height multiplier for every coefficient across almost all samples. -/

namespace SigmaWren
noncomputable section
open SigmaEcho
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
variable {u v : Ultrafilter ℕ} {M : ℕ → ℕ} {A : Type}
variable {D : ℕ → Derivation ℚ (U u) (U u)} {x z : ℕ → U u} {q r a y b : ℕ → ℕ → ℕ}
variable {w t : U (together v u)} {H : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}
open SigmaContact (Cube)

variable {ι : Type} [Fintype ι]

theorem collect (t : Tendsto (scale M ε) (together v u) atTop)
    (p : ∀ i,0<ε i) (f : ι → ℕ → U u)
    (g : ¬LinearIndependent ↥(family v H ⊓ small t) (fun j => combine v u (f j))) :
    ∃ C : ℝ,∀ᶠ i in v,Equation M C (ε i) (H i) (fun j => f j i) := by
  rw [Fintype.linearIndependent_iff] at g
  push Not at g
  obtain ⟨b,e,k,h⟩ := g
  let c (j : ι) := (b j).val
  have z : ∀ᶠ i in v,split (c k) i≠0 := by
    rw [←neq,all]
    exact fun e => h (Subtype.ext e)
  have m := descend c f e
  have j (a : ι) : ∃ C : ℝ,∀ᶠ i in v,split (c a) i∈H i ∧ Low u M (C*ε i) (split (c a) i) := by
    have w : c a∈small t := (b a).property.2
    rw [←all (c a),within t] at w
    obtain ⟨C,hC⟩ := w
    refine ⟨C,?_⟩
    filter_upwards [show ∀ᶠ i in v,split (c a) i∈H i from (b a).property.1,hC] with i s l
    exact ⟨s,by simpa only [Low,mul_assoc] using l⟩
  choose B l using j
  obtain ⟨C,s⟩ := Finite.bddAbove_range B
  refine ⟨C,?_⟩
  filter_upwards [z,m,eventually_all.mpr l] with i n y a
  refine ⟨fun j => split (c j) i,⟨k,n⟩,y,fun j => ⟨(a j).1,?_⟩⟩
  unfold Low
  filter_upwards [show ∀ᶠ k in u,height ((split (c j) i).rep k)≤ B j*ε i*rate M k from
    (a j).2] with k b
  exact b.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (s (Set.mem_range_self j)) (p i).le)
    (Real.log_natCast_nonneg _))

#print axioms collect
end
end SigmaWren

/-! Pass the bounded box of monomials to and from the sampled field. -/

namespace SigmaWren
noncomputable section
open SigmaEcho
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
variable {u v : Ultrafilter ℕ} {M : ℕ → ℕ} {A : Type}
variable {D : ℕ → Derivation ℚ (U u) (U u)} {x z : ℕ → U u} {q r a y b : ℕ → ℕ → ℕ}
variable {w t : U (together v u)} {H : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}
open SigmaContact (Cube)

def rows (u : Ultrafilter ℕ) (a q r : ℕ → ℕ) :=
  powers (N u a) (N u q) (N u r) 72

lemma cols (v u : Ultrafilter ℕ) (a q r : ℕ → ℕ → ℕ) :
    (fun j => combine v u (fun i => rows u (a i) (q i) (r i) j))=
      rows (together v u) (join a) (join q) (join r) := by
  funext j
  unfold rows powers
  rw [←number,←number,←number,←map_pow,←map_pow,←map_pow,←map_mul,←map_mul]
  rfl

#print axioms rows
#print axioms cols
end
end SigmaWren

/-! Along a family with decreasing error one uniform coefficient bound holds almost everywhere. -/

namespace SigmaWren
noncomputable section
open SigmaEcho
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
variable {u v : Ultrafilter ℕ} {M : ℕ → ℕ} {A : Type}
variable {D : ℕ → Derivation ℚ (U u) (U u)} {x z : ℕ → U u} {q r a y b : ℕ → ℕ → ℕ}
variable {w t : U (together v u)} {H : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}
open SigmaContact (Cube)

theorem obtain_equation (l : Tendsto M u atTop) (h : Tendsto ε v (nhds 0)) (p : ∀ i,0<ε i)
    (g : ∀ᶠ i in v,Data u M (a i) (q i) (r i) (y i))
    (mq : ∀ᶠ i in v,∀ᶠ j in u,M j≤ q i j) (mr : ∀ᶠ i in v,∀ᶠ j in u,M j≤ r i j)
    (n : ∀ᶠ i in v,s i≠0) (o : ∀ᶠ i in v,square u (a i) (q i) (r i) (y i))
    (m : ∀ᶠ i in v,Motion (H i) (D i) (s i) (a i) (q i) (r i) (y i))
    (c : ∀ᶠ i in v,Control M (ε i) (H i) (D i))
    (b : ∀ᶠ i in v,Low u M (ε i) (s i)) :
    ∃ C : ℝ,∀ᶠ i in v,Equation M C (ε i) (H i) (rows u (a i) (q i) (r i)) := by
  have t := top v l p
  have w := motion m
  have i := below (tends v l) t (negligible l h)
  have d := Operates.of_motion w (action_add v D) (action_mul v D)
    (fun _ a z => controlled t c a z)
  have z : combine v u s∈small t :=
    (within t).mpr ⟨1,by simpa only [one_mul,Low] using b⟩
  have a₀ := dependence (tends v l) (data g) (lower mq) (lower mr) (neq.mpr n) (mix o) w
    (F:=family v H ⊓ small t) (inf_le_right.trans i) inf_le_left ⟨w.ms,z⟩ d
  exact collect t p (fun j i => rows u (a i) (q i) (r i) j) (by rw [cols];exact a₀)

#print axioms obtain_equation
end
end SigmaWren

/-! Uniform linear height control of a genuine polynomial relation in the three prime factors. -/

namespace SigmaWren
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

theorem uniform (l : Tendsto M u atTop) :
    ∃ C : ℝ,1≤ C ∧ ∀ (ε : ℝ) (_ : 0<ε) (_ : C*ε<2) (a q r y : ℕ → ℕ)
      (H : Subfield (U u)) (D : Derivation ℚ (U u) (U u)) (s : U u),
      Data u M a q r y → (∀ᶠ i in u,M i≤ q i) → (∀ᶠ i in u,M i≤ r i) → s≠0 →
      square u a q r y → Motion H D s a q r y → Control M ε H D → Low u M ε s →
      Equation M C ε H (rows u a q r) := by
  by_contra! h
  choose ε p t a q r y H D s g mq mr n o m c b f using
    fun i : ℕ => h ((i:ℝ)+1) (by simp)
  obtain ⟨C,hC⟩ := obtain_equation l (dwindles p t) p (.of_forall g)
    (.of_forall mq) (.of_forall mr) (.of_forall n) (.of_forall o)
    (.of_forall m) (.of_forall c) (.of_forall b)
  obtain ⟨j,hj⟩ := exists_nat_gt C
  have z : ∀ᶠ i in hyperfilter ℕ,j≤ i := Nat.hyperfilter_le_atTop (eventually_ge_atTop j)
  obtain ⟨i,k,e⟩ := (z.and hC).exists
  exact f i (e.mono (hj.le.trans ((Nat.cast_le.mpr k).trans
    (le_add_of_nonneg_right zero_le_one))) (p i).le)

#print axioms uniform
end
end SigmaWren

/-! Any normalized row in the balanced range either earns the threshold or satisfies a small equation. -/

namespace SigmaWren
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
open SigmaQuota

theorem alternative (l : Tendsto M u atTop) :
    ∃ C : ℝ,1≤ C ∧ ∀ (ε : ℝ) (_ : 0<ε) (_ : ε<1) (_ : C*ε<2)
      (a q r y b : ℕ → ℕ) (H : IntermediateField ℚ (U u)) (D : Derivation ℚ (U u) (U u)),
      Cells u M a q r y b → Row H D a q r → (∀ z∈H,D z∈H) →
      slope D r≠0 → 1+slope D r≠0 →
      Wins M H D ε ∨ Equation M C ε H.toSubfield (rows u a q r) := by
  obtain ⟨C,h,u₀⟩ := SigmaWren.uniform l
  refine ⟨C,h,?_⟩
  intro ε p e j a q r y b H D c w f n k
  by_cases v : Wins M H D ε
  · exact .inl v
  right
  have g := c.check l
  have m := w.critical g l f k e v
  refine u₀ ε p j _ _ _ _ _ _ _ g.toData (c.mono fun _ z => z.box.2.1)
    (c.mono fun _ z => z.box.2.2.1) n ?_ m (w.control v p.le) (w.slope_low v)
  unfold square
  rw [g.eq,mul_div_cancel_right₀ _ (pow_ne_zero _ (show N u y≠0 from prime_nz g.py))]
  exact nat_place ..

#print axioms alternative
end
end SigmaWren
