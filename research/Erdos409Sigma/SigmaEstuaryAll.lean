import SigmaHarborGrid

/-! A uniform correction for an unbalanced triple at any fixed power bound. -/

/- For an arbitrary fixed power bound, enlarge the monomial cube linearly in the height budget. The number of monomials exceeds the local order bound times the dimension of the residue space. -/

namespace SigmaEstuary
noncomputable section


def degree (w : ℕ) := 100*(w+1)
def spanCost (w : ℕ) := 3*degree w
def limit (w : ℕ) := spanCost w*(w+1)+1

lemma six (w : ℕ) : 6≤ spanCost w := by unfold spanCost degree;omega
lemma count (w : ℕ) :
    ¬ (degree w+1)^3 ≤ limit w*(8*(3*degree w+1)) := by
  rw [not_le]
  unfold limit spanCost degree
  ring_nf
  omega

#print axioms six
#print axioms count

end
end SigmaEstuary

/- Allow arbitrary height ratios by using a cube of growing degree. Adapted from SigmaContactDependence, SigmaContactAlternatives and SigmaEchoResonance. -/

namespace SigmaEstuary
noncomputable section
open SigmaContact SigmaEcho
variable {width : ℕ}
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

theorem wide_dependence [CharZero F] [CharZero R] (f : Flow F D) (hs : 1+s≠0)
    (e : D a=(-2*(1+s)) • a) (p : D q=q) (h : D r=s • r)
    (m : φ (output a q r)=0) (l : φ (D (output a q r))=0)
    (o : ShortOrder φ t (limit width) (box F a q r (degree width))) (v : φ t=0) (w : φ (D t)≠0) :
    ¬LinearIndependent F (powers a q r (degree width)) := by
  intro i
  have y := f.clamp hs e p h m l o v w
  rw [box_dim i] at y
  exact count width y


theorem wide_alternatives [CharZero F] [CharZero R] [IsDomain K]
    (f : Flow F D) (hs : 1+s≠0) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r) (u : q≠0) (w : r≠0)
    (l : LinearIndependent F (fun i : ℕ => source a q r^i))
    (m : φ (output a q r)=0) (z : φ (D (output a q r))=0)
    (g : ∀ x, φ x=0 → t∣x) (v : φ t=0) (b : φ q≠0 ∨ φ r≠0)
    (o : ShortOrder φ t (limit width) (box F a q r (degree width))) :
    Resonance D s (spanCost width) := by
  by_cases j : φ (D t)=0
  · refine (fixed_root f e p h m ?_ b).mono (six width)
    intro x hx
    obtain ⟨c,rfl⟩ := g _ hx
    rw [f.prod,map_add,map_mul,map_mul,j,v,zero_mul,zero_mul,add_zero]
  exact resonance f e p h l u w (wide_dependence f hs e p h m z o v j)


theorem force [CharZero F] [CharZero R] [IsDomain K]
    (f : Flow F D) (ch : ∀ x y : K,x∣y ∨ y∣x) (uv : ∀ x,φ x≠0 → IsUnit x)
    (hs : 1+s≠0) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r) (u : q≠0) (w : r≠0)
    (l : LinearIndependent F (fun i : ℕ => source a q r^i))
    (m : φ (output a q r)=0) (z : φ (D (output a q r))=0)
    (b : φ q≠0 ∨ φ r≠0)
    (o : ∀ x∈box F a q r (degree width),x≠0 → ∀ t,φ t=0 → ¬t^(limit width)∣x) :
    Resonance D s (spanCost width) := by
  by_cases j : ∀ x,φ x=0 → φ (D x)=0
  · exact (fixed_root f e p h m j b).mono (six width)
  push Not at j
  obtain ⟨t,g,v⟩ := j
  have i (x) (hx : φ x=0) := generator f ch uv v hx
  refine wide_alternatives f hs e p h u w l m z i g b ?_
  exact fun x hx n => divide i _ (o x hx n t g)

#print axioms wide_dependence
#print axioms wide_alternatives
#print axioms force

end
end SigmaEstuary

/- The growing cube has normalized height below the valuation threshold for every fixed width. Based on the short-height proof in SigmaEcho. -/

namespace SigmaEstuary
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
variable {width : ℕ}

def Sized (width : ℕ) (u : Ultrafilter ℕ) (M a : ℕ → ℕ) :=
  ∀ᶠ i in u,rate a i≤((width:ℝ)+1)*rate M i

lemma Sized.short (l : Tendsto M u atTop) (h : Sized width u M a) :
    Short l ((width:ℝ)+1) (N u a) := by
  refine short_mk.mpr ⟨nat_mem l a,?_⟩
  apply (Tiny.const (rate_top l) 0).mono
  filter_upwards [h] with i e
  rw [sub_le_iff_le_add,zero_add,size,Rat.cast_natCast]
  exact max_le (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) e

lemma monomial_cost (l : Tendsto M u atTop) (ha : Sized width u M a) (hq : Sized width u M q) (hr : Sized width u M r)
    (t : SigmaContact.Cube (degree width)) :
    Short l ((spanCost width:ℝ)*((width:ℝ)+1)) (powers (N u a) (N u q) (N u r) (degree width) t) := by
  apply Short.mono ((((ha.short l).pow t.1.val).mul ((hq.short l).pow t.2.1.val)).mul
    ((hr.short l).pow t.2.2.val))
  rw [←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show t.1.val+t.2.1.val+t.2.2.val≤ spanCost width by unfold spanCost;omega)

lemma box_height [Algebra F K] (l : Tendsto M u atTop) (c : F≤ Base l)
    (e : ∀ t : F,(algebraMap F K t).val=t.val)
    (ha : Sized width u M a) (hq : Sized width u M q) (hr : Sized width u M r)
    {A Q R X : K} (u₁ : A.val=N u a) (u₂ : Q.val=N u q) (u₃ : R.val=N u r)
    (h : X∈box F A Q R (degree width)) : Short l ((spanCost width:ℝ)*((width:ℝ)+1)) X.val := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,rfl⟩ := hx
    simp only [powers,Subring.coe_mul,Subring.coe_pow,u₁,u₂,u₃]
    exact monomial_cost l ha hq hr t
  | zero => exact (constant (zero_mem (Base l))).mono (by positivity)
  | add x y _ _ hx hy => exact hx.add hy
  | smul t x _ hx =>
    rw [Algebra.smul_def,Subring.coe_mul,e]
    simpa only [zero_add] using (constant (c t.property)).mul hx

lemma exclude_height (p : ∀ᶠ i in u,(y i).Prime) (b : ∀ᶠ i in u,M i≤ y i)
    (n : x≠0) (h : Short l ((spanCost width:ℝ)*((width:ℝ)+1)) x) : x/N u y^(limit width)∉place u y := by
  intro t
  have a := price p n (limit width) t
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
  unfold limit at e
  push_cast at e
  have v' : (0:ℝ)< (spanCost width:ℝ)*((width:ℝ)+1)+1 := by positivity
  have j' := mul_le_mul_of_nonneg_left j v'.le
  linarith only [e,g,v,j',f]

lemma no_power (p : ∀ᶠ i in u,(y i).Prime) (b : ∀ᶠ i in u,M i≤ y i)
    (k : K≤ place u y) {X t : K} (n : X≠0) (h : Short l ((spanCost width:ℝ)*((width:ℝ)+1)) X.val)
    (v : Vanishes u y t.val) : ¬t^(limit width)∣X := by
  rintro ⟨r,e⟩
  apply exclude_height p b (fun g => n (Subtype.ext g)) h
  rw [e,Subring.coe_mul,Subring.coe_pow,mul_div_right_comm,←div_pow]
  exact mul_mem (pow_mem v _) (k r.property)

#print axioms Sized.short
#print axioms monomial_cost
#print axioms box_height
#print axioms exclude_height
#print axioms no_power

end
end SigmaEstuary

/- At a critical repeated output the logarithmic signal uses bounded integer coefficients depending only on the input exponent. Based on the contact argument of SigmaEchoDetect. -/

namespace SigmaEstuary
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
variable {width : ℕ}

structure Packet (width : ℕ) (u : Ultrafilter ℕ) (M a q r y : ℕ → ℕ) : Prop where
  py : ∀ᶠ i in u,(y i).Prime
  pq : ∀ᶠ i in u,(q i).Prime
  pr : ∀ᶠ i in u,(r i).Prime
  dis : ∀ᶠ i in u,q i≠r i
  lower : ∀ᶠ i in u,M i≤ a i
  high : ∀ᶠ i in u,M i≤ y i
  ba : Sized width u M a
  bq : Sized width u M q
  br : Sized width u M r

def Trace (width : ℕ) (F : Subfield (U u)) (D : U u → U u) (s : U u) :=
  ∃ m n : ℤ,m.natAbs≤(spanCost width) ∧ n.natAbs≤(spanCost width) ∧ (m≠0 ∨ n≠0) ∧
    ∃ c∈F,c≠0 ∧ D c=((m:U u)+n*s)*c

lemma make_trace [Algebra F K] (h : Operates F K D)
    (i : ∀ t : F,(algebraMap F K t).val=t.val)
    {s : F} (r : Resonance h.op s (spanCost width)) : Trace width F D s.val := by
  obtain ⟨m,n,a,b,v,c,k,z⟩ := r
  refine ⟨m,n,a,b,v,c.val,c.property,(fun g => k (Subtype.ext g)),?_⟩
  have e := congrArg Subtype.val z
  change D (algebraMap F K c).val=(algebraMap F K _).val at e
  rw [i,i] at e
  change D c.val=F.subtype (((m:F)+n*s)*c) at e
  simpa only [map_mul,map_add,map_intCast] using! e

theorem detect (l : Tendsto M u atTop) (g : Packet width u M a q r y)
    (m : Motion H D x a q r y) (le : F≤ Base l) (sub : F≤ H) (s : x∈F)
    (d : Operates F (localRing H y) D) : Trace width F D x := by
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
  apply make_trace d i (s:=S)
  refine SigmaEstuary.force (φ:=φ) (a:=A) (q:=Q) (r:=R) f (chain g.py)
    (fun w h => unit g.py w (mt (e w).mpr h)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ((e _).mpr m.out) ((e _).mpr m.der) ?_ ?_
  · exact fun h => m.ns (congrArg Subtype.val h)
  · rw [Algebra.smul_def]
    apply Subtype.ext
    rw [Subring.coe_mul,i]
    change D (N u a)=F.subtype (-2*(1+S))*N u a
    simpa only [map_mul,map_neg,map_ofNat,map_add,map_one] using! m.da
  · exact Subtype.ext m.dq
  · rw [Algebra.smul_def]
    exact Subtype.ext m.dr
  · exact fun h => prime_nz g.pq (congrArg Subtype.val h)
  · exact fun h => prime_nz g.pr (congrArg Subtype.val h)
  · exact independent l le i (absent l g.lower (g.pq.mono fun _ h => h.pos)
      (g.pr.mono fun _ h => h.pos))
  · exact (either g.py g.pq g.pr g.dis).imp (fun h => mt (e Q).mp h) (fun h => mt (e R).mp h)
  · intro w hw n t ht
    exact SigmaEstuary.no_power g.py g.high inf_le_right n (SigmaEstuary.box_height l le i g.ba g.bq g.br
      (A:=A) (Q:=Q) (R:=R) rfl rfl rfl hw) ((e t).mp ht)

#print axioms Packet
#print axioms Trace
#print axioms make_trace
#print axioms detect

end
end SigmaEstuary

/- Descend the bounded relation from the iterated ultrafilter. This extends SigmaEchoSample with the width as a parameter. -/

namespace SigmaEstuary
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
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (Flow ShortOrder box powers source output Resonance)
open SigmaLookup (Base)
open SigmaDenominators (regular cost mem_regular cost_le cost_pos nat_mem)
open SigmaSum (size size_mul size_sub)
open SigmaExcess (den_eq split_height)
open SigmaEcho
variable {width : ℕ}
variable {u v : Ultrafilter ℕ} {M : ℕ → ℕ} {A : Type}
variable {D : ℕ → Derivation ℚ (U u) (U u)} {x z : ℕ → U u} {q r a y b : ℕ → ℕ → ℕ}
variable {w t : U (together v u)} {H : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}

lemma packets (g : ∀ᶠ i in v,Packet width u M (a i) (q i) (r i) (y i)) :
    Packet width (together v u) (repeated M) (join a) (join q) (join r) (join y) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply often.mpr <;>
    simp only [repeated,rate,joined]
  · exact g.mono fun _ h => h.py
  · exact g.mono fun _ h => h.pq
  · exact g.mono fun _ h => h.pr
  · exact g.mono fun _ h => h.dis
  · exact g.mono fun _ h => h.lower
  · exact g.mono fun _ h => h.high
  · exact g.mono fun _ h => h.ba
  · exact g.mono fun _ h => h.bq
  · exact g.mono fun _ h => h.br

def Reply (width : ℕ) (M : ℕ → ℕ) (C ε : ℝ) (H : Subfield (U u)) (D : U u → U u) (s : U u) :=
  ∃ m n : ℤ,m.natAbs≤(spanCost width) ∧ n.natAbs≤(spanCost width) ∧ (m≠0 ∨ n≠0) ∧
    ∃ c∈H,c≠0 ∧ D c=((m:U u)+n*s)*c ∧
      ∀ᶠ i in u,height (c.rep i)≤ C*(ε*rate M i)

lemma descend (t : Tendsto (scale M ε) (together v u) atTop)
    (h : Trace width (family v H ⊓ small t) (action v D) (combine v u s)) :
    ∃ C : ℝ,∀ᶠ i in v,Reply width M C (ε i) (H i) (D i) (s i) := by
  obtain ⟨m,n,p,q,r,c,⟨g,b⟩,z,e⟩ := h
  change c∈small t at b
  rw [←all c,within t] at b
  obtain ⟨C,hC⟩ := b
  rw [←all c,neq] at z
  rw [←all c,action_at,←log_rate,compare] at e
  refine ⟨C,?_⟩
  filter_upwards [show ∀ᶠ i in v,split c i∈H i from g,hC,z,e] with i j a w k
  exact ⟨m,n,p,q,r,split c i,j,w,k,a⟩

theorem sample (l : Tendsto M u atTop) (h : Tendsto ε v (nhds 0)) (p : ∀ i,0<ε i)
    (g : ∀ᶠ i in v,Packet width u M (a i) (q i) (r i) (y i))
    (m : ∀ᶠ i in v,Motion (H i) (D i) (s i) (a i) (q i) (r i) (y i))
    (c : ∀ᶠ i in v,Control M (ε i) (H i) (D i))
    (b : ∀ᶠ i in v,Low u M (ε i) (s i)) :
    ∃ C : ℝ,∀ᶠ i in v,Reply width M C (ε i) (H i) (D i) (s i) := by
  have t := top v l p
  have w := motion m
  have i := below (tends v l) t (negligible l h)
  have d := Operates.of_motion w (action_add v D) (action_mul v D)
    (fun _ a z => controlled t c a z)
  have z : combine v u s∈small t :=
    (within t).mpr ⟨1,by simpa only [one_mul,Low] using b⟩
  exact descend t (SigmaEstuary.detect (tends v l) (packets g) w (inf_le_right.trans i)
    inf_le_left ⟨w.ms,z⟩ d)

#print axioms packets
#print axioms Reply
#print axioms descend
#print axioms sample

end
end SigmaEstuary

/- Uniform height correction for triples with any fixed power upper bound. The constants need no balance condition. -/

namespace SigmaEstuary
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
variable {width : ℕ}

lemma Reply.mono {ε : ℝ} (p : 0≤ε) (e : c≤ d)
    (h : Reply width M c ε H D x) : Reply width M d ε H D x := by
  obtain ⟨m,n,a,b,y,w,g,t,f,h⟩ := h
  refine ⟨m,n,a,b,y,w,g,t,f,h.mono fun i hi => hi.trans ?_⟩
  exact mul_le_mul_of_nonneg_right e (mul_nonneg p (Real.log_natCast_nonneg _))

lemma Reply.full (g : Packet width u M a q r y) (m : Motion H D x a q r y)
    {ε C : ℝ} (e : (width:ℝ)+1≤ C*ε) : Reply width M C ε H D x := by
  refine ⟨1,0,by have := six width;norm_num;omega,by simp,.inl one_ne_zero,N u q,m.mq,prime_nz g.pq,?_,?_⟩
  · simpa only [Int.cast_one,Int.cast_zero,zero_mul,add_zero,one_mul] using m.dq
  filter_upwards [g.pq,g.bq,eventually_rep_mk u (fun i => (q i:ℚ))] with i p h k
  rw [show (N u q).rep i=(q i:ℚ) from k,log_nat p.ne_zero,←mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right e
    (Real.log_natCast_nonneg _))

lemma shrinks {ε : ℕ → ℝ} (p : ∀ i,0<ε i) (h : ∀ i : ℕ,((i:ℝ)+1)*ε i<(width:ℝ)+1) :
    Tendsto ε (hyperfilter ℕ) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro δ d
  obtain ⟨n,k⟩ := exists_nat_gt (((width:ℝ)+1)/δ)
  have a : ∀ᶠ i in hyperfilter ℕ,n≤ i := Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
  filter_upwards [a] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_pos (p i)]
  apply lt_of_mul_lt_mul_left _ (show 0≤(i:ℝ)+1 by positivity)
  refine (h i).trans ?_
  exact (div_lt_iff₀ d).mp (k.trans ((Nat.cast_le.mpr hi).trans_lt (lt_add_one _)))

theorem uniform (width : ℕ) (l : Tendsto M u atTop) :
    ∃ C : ℝ,1≤ C ∧ ∀ (ε : ℝ) (_ : 0<ε) (a q r y : ℕ → ℕ)
      (H : Subfield (U u)) (D : Derivation ℚ (U u) (U u)) (s : U u),
      Packet width u M a q r y → Motion H D s a q r y → Control M ε H D → Low u M ε s →
      Reply width M C ε H D s := by
  by_contra! h
  choose ε p a q r y H D s g m c b n using
    fun i : ℕ => h ((i:ℝ)+1) (by simp)
  have k := shrinks (width:=width) p (fun i => lt_of_not_ge fun e =>
    n i (Reply.full (g i) (m i) e))
  obtain ⟨C,hC⟩ := SigmaEstuary.sample l k p (.of_forall g) (.of_forall m) (.of_forall c) (.of_forall b)
  obtain ⟨j,hj⟩ := exists_nat_gt C
  have t : ∀ᶠ i in hyperfilter ℕ,j≤ i := Nat.hyperfilter_le_atTop (eventually_ge_atTop j)
  obtain ⟨i,k,e⟩ := (t.and hC).exists
  exact n i (e.mono (p i).le (hj.le.trans ((Nat.cast_le.mpr k).trans (le_add_of_nonneg_right
    zero_le_one))))

#print axioms Reply.mono
#print axioms Reply.full
#print axioms shrinks
#print axioms uniform

end
end SigmaEstuary
