import SigmaOriolePaper
import SigmaRankAll

/-! No infinite positive regular path under a finite alphabet of expanding affine transformations. -/

/-! A diverging integer of negligible height supplies a transcendental element of the constant field. -/

namespace SigmaNightjar
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}

open Polynomial

lemma rationalConstant (u : Ultrafilter ℕ) (a : ℚ) :
    liftQ u (fun _ => a)=algebraMap ℚ (U u) a := by
  exact (liftQ u).toRatAlgHom.commutes a

lemma rationalBase (h : IsAlgebraic ℚ x) : ∃ p : ℚ,algebraMap ℚ (U u) p=x := by
  obtain ⟨P,s,v⟩ := h
  have t : liftQ u (fun i => P.eval (x.rep i))=0 := by
    have w : (fun i => P.eval (x.rep i))=aeval x.rep P := by
      simp only [aeval_pi_apply,coe_aeval_eq_eval]
    rw [w]
    exact (aeval_algHom_apply (liftQ u).toRatAlgHom x.rep P).symm.trans
      (by change aeval (liftQ u x.rep) P=0;rw [show liftQ u x.rep=x from mk_rep _,v])
  have w : ∀ᶠ i in u,∃ p∈P.roots.toFinset,p=x.rep i :=
    (mk_eq_zero.mp t).mono fun i h => ⟨_,Multiset.mem_toFinset.mpr
      ((mem_roots s).mpr h),rfl⟩
  obtain ⟨p,_,g⟩ := (Ultrafilter.eventually_exists_mem_iff P.roots.toFinset.finite_toSet).mp w
  exact ⟨p,(rationalConstant u p).symm.trans (mk_eq_iff.mpr g)⟩

#print axioms rationalBase

lemma parameter (l : Tendsto V u atTop) :
    ∃ x ∈ Base l,Transcendental ℚ x := by
  let f := fun i => ⌊rate V i⌋₊
  have g : Tendsto f u atTop := tendsto_nat_floor_atTop.comp (rate_top l)
  refine ⟨liftQ u (fun i => (f i:ℚ)),?_,?_⟩
  · apply lift_little.mpr
    intro ε h
    filter_upwards [g.eventually (eventually_gt_atTop 0),
      (rate_top l).eventually (eventually_ge_atTop 0),
      (rate_top l).eventually (Real.isLittleO_log_id_atTop.bound h)] with i a r e
    rw [id,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg r] at e
    rw [log_nat a.ne']
    exact (Real.log_le_log (by exact_mod_cast a) (Nat.floor_le r)).trans
      ((le_abs_self _).trans e)
  intro k
  obtain ⟨y,h⟩ := rationalBase k
  rw [← rationalConstant] at h
  have eq : ∀ᶠ i in u,y=(f i:ℚ) := by
    filter_upwards [mk_eq_iff.mp h,eventually_rep_mk u (fun i => (f i:ℚ))] with i a b
    exact a.trans b
  obtain ⟨i,a,b⟩ := (eq.and
    ((tendsto_natCast_atTop_atTop (R:=ℚ) |>.comp g).eventually (eventually_gt_atTop y))).exists
  exact b.ne a

#print axioms parameter
end
end SigmaNightjar

/-! Restrictions to finitely generated subfields preserve finite sums and their asymptotic vanishing. -/

namespace SigmaNightjar
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)

def Falls (w : U u → ℝ≥0) (f : ℕ → U u) :=
  ∀ δ : ℝ≥0,0 < δ → ∀ᶠ i in atTop,w (f i) < δ

def Block (l : Tendsto V u atTop) (x : U u) :=
  x ∈ small (rate_top l) ∧ x ≠ 0 ∧ Sparse u (rate V) x ∧ x ∈ regular l

lemma restrict_sum {B : Type} [Field B] {w : U u → ℝ≥0}
    {v : Valuation B ℝ≥0} (φ : B →+* U u) (e : ∀ y,v y=w (φ y))
    {z : ℕ → B} {b : I → B} (a : ∀ n,φ (z n)=Z n) (d : ∀ i,φ (b i)=c i) :
    Test v z j b ↔ Falls w (sums (fun i => Z i*c (j i))) := by
  simp only [Test,Vanish,Falls,sums,e,map_sum,map_mul,a,d]

lemma model (l : Tendsto V u atTop) (h : ∀ x ∈ S,x ∈ small (rate_top l)) :
    Model (rate V) (adjoin ℚ S).val.toRingHom := by
  have k : (adjoin ℚ S).toSubfield ≤ small (rate_top l) := by
    apply adjoin_le_subfield
    · rintro _ ⟨q,rfl⟩
      exact SubfieldClass.ratCast_mem _ q
    exact fun _ => h _
  exact ⟨rate_top l,fun y => k y.property⟩

lemma belongs {K : IntermediateField ℚ (U u)} (h : S ⊆ (K:Set (U u))) {y : K}
    (e : (y:U u) ∈ adjoin ℚ S) : y ∈ adjoin ℚ (SigmaOriole.pull K S) := by
  have m : K.val '' SigmaOriole.pull K S = S :=
    Set.image_preimage_eq_of_subset fun z hz => ⟨⟨z,h hz⟩,rfl⟩
  have w : (y:U u) ∈ (adjoin ℚ (SigmaOriole.pull K S)).map K.val := by
    rwa [adjoin_map,m]
  obtain ⟨x,hx,a⟩ := w
  exact K.val.injective a ▸ hx

#print axioms restrict_sum
#print axioms model
#print axioms belongs
end
end SigmaNightjar

/-! Remove the model and all assumptions on the algebraic relation of the coefficient tuple to the slopes. -/

namespace SigmaNightjar
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)

set_option maxHeartbeats 550000 in
lemma with_parameter [Finite I] (l : Tendsto V u atTop)
    (f : S.Finite) (s : ∀ x ∈ S, Block l x) (r : t ∈ S)
    (ht : t ∈ Base l) (tr : Transcendental ℚ t)
    (q : ∀ n,Z n ∈ adjoin ℚ S) (z : ∀ n,Z n ≠ 0 ∧ Sparse u (rate V) (Z n))
    (a : ∀ i,c i ∈ small (rate_top l)) (g : Falls (value V) Z)
    (h : Falls (SigmaOriole.norm p V) (sums (fun i => Z i*c (j i)))) :
    Falls (value V) (sums (fun i => Z i*c (j i))) := by
  let K := adjoin ℚ (S ∪ Set.range c)
  let _ : Algebra.EssFiniteType ℚ K :=
    essFiniteType_iff.mpr (fg_adjoin_of_finite (f.union (Set.finite_range c)))
  have k : S ⊆ (K:Set (U u)) := Set.subset_union_left.trans (subset_adjoin _ _)
  have M : Model (rate V) K.val.toRingHom := by
    apply model l
    rintro x (b|⟨i,rfl⟩)
    · exact (s _ b).1
    exact a _
  let t' : K := ⟨t,k r⟩
  let b : I → K := fun i => ⟨c i,subset_adjoin _ _ (Or.inr ⟨i,rfl⟩)⟩
  let d : ℕ → K := fun n => ⟨Z n,adjoin_le_iff.mpr k (q n)⟩
  have l₁ : Test (padic p l M) d j b ↔
      Falls (SigmaOriole.norm p V) (sums (fun i => Z i*c (j i))) :=
    restrict_sum K.val.toRingHom (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have l₂ : Test (arch l M) d j b ↔ Falls (value V) (sums (fun i => Z i*c (j i))) :=
    restrict_sum K.val.toRingHom (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  apply l₂.mp
  have ff : (SigmaOriole.pull K S).Finite := f.preimage K.val.injective.injOn
  refine SigmaOriole.compare M ff ?_ ?_ (t:=t') r ht (fun h => tr (h.algHom K.val))
    (fun n => belongs k (q n)) ?_ g (l₁.mpr h)
  · intro y hy
    have w := s y.val hy
    exact ⟨fun e => w.2.1 (congrArg Subtype.val e),w.2.2.1⟩
  · exact fun y hy => (s y.val hy).2.2.2
  · exact fun n => ⟨fun e => (z n).1 (congrArg Subtype.val e),(z n).2⟩

theorem compare [Finite I] (l : Tendsto V u atTop)
    (f : S.Finite) (s : ∀ x ∈ S, Block l x)
    (q : ∀ n,Z n ∈ adjoin ℚ S) (z : ∀ n,Z n ≠ 0 ∧ Sparse u (rate V) (Z n))
    (a : ∀ i,c i ∈ small (rate_top l)) (g : Falls (value V) Z)
    (h : Falls (SigmaOriole.norm p V) (sums (fun i => Z i*c (j i)))) :
    Falls (value V) (sums (fun i => Z i*c (j i))) := by
  obtain ⟨t,m,w⟩ := parameter l
  have e : t ≠ 0 := fun u => w (u.symm ▸ isAlgebraic_zero)
  refine with_parameter l (f.insert t) ?_ (Set.mem_insert _ _) m w
    (fun n => adjoin.mono ℚ _ _ (Set.subset_insert _ _) (q n)) z a g h
  rintro x (rfl|b)
  · exact ⟨little_le _ m,e,sparse_of_little _ m e,
      (SigmaOriole.whole_iff (l:=l)).mpr (whole_little _ m)⟩
  exact s _ b

#print axioms with_parameter
#print axioms compare
end
end SigmaNightjar

/-! A bound on the radical confines all denominator contributions to a fixed finite set of places. -/

namespace SigmaNightjar
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open Real (log exp)
variable {d a : ℕ → ℕ} {B J n : ℕ}

def places (B : ℕ) : Finset (Place ℚ) :=
  (Place.hasFiniteSupport_log (B.factorial:ℚ)).toFinset

lemma supported (b : rad n ≤ B) (hn : 0 < n) :
    log (n:ℝ) ≤ ∑ v ∈ places B,localDen ((n:ℚ)⁻¹) v := by
  have t : log (n:ℝ) ≤ den ((n:ℚ)⁻¹) := by
    simpa using den_ratio hn (Nat.zero_lt_one) (Nat.coprime_one_right n)
  apply t.trans_eq
  change ∑ᶠ v : Place ℚ,v.weight * localDen ((n:ℚ)⁻¹) v = _
  simp only [Place.rat_weight,one_mul]
  apply finsum_eq_sum_of_support_subset
  intro v hv
  change v ∈ places B
  let t : (Function.support (fun v : Place ℚ => log (v.abv (B.factorial:ℚ)))).Finite :=
    Place.hasFiniteSupport_log _
  apply (t.mem_toFinset (a:=v)).mpr
  change log (v.abv (B.factorial:ℚ)) ≠ 0
  cases v with
  | inf v => exact (hv rfl).elim
  | fin v =>
    rw [Place.abv_fin]
    intro h
    have g : v.abv (B.factorial:ℚ)=1 :=
      (Real.exp_log (v.abv.pos (by exact_mod_cast (Nat.factorial_pos B).ne'))).symm.trans
        ((congrArg Real.exp h).trans Real.exp_zero)
    have k := unit_dvd v (Nat.dvd_factorial (show 0 < rad n from Nat.radical_pos n) b) g
    have e := unit_dvd v (show n ∣ (rad n)^n from Nat.dvd_radical_pow_self hn.ne')
      (by rw [Nat.cast_pow,map_pow,k,one_pow])
    apply hv
    simp [localDen,e]

#print axioms places
#print axioms supported
end
end SigmaNightjar

/-! An exponentially large integer of bounded radical loses a positive fraction at one finite place. -/

namespace SigmaNightjar
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open Real (log exp)
variable {d a : ℕ → ℕ} {B J n : ℕ}

lemma negligible (s : N u d ∈ small (rate_top l))
    (m : ∀ p : FinPlace ℚ,1 ≤ SigmaOriole.norm p V (N u d)) (v : Place ℚ) :
    Tiny u (rate V) (fun i => localDen ((d i:ℚ)⁻¹) v) := by
  cases v with
  | inf v => exact Tiny.const (rate_top l) 0
  | fin p =>
    have n : N u d ≠ 0 := by
      have h := m p
      rintro e
      rw [e,SigmaOriole.zero] at h
      exact one_ne_zero (le_antisymm h zero_le)
    have b := m p
    rw [←NNReal.coe_le_coe,NNReal.coe_one,SigmaOriole.eval _ _ n,Real.one_le_exp_iff] at b
    intro ε e
    have k : -ε < SigmaOriole.order p V (N u d) := (neg_neg_of_pos e).trans_le b
    filter_upwards [(SigmaOriole.limit p (l:=l) s).eventually (lt_mem_nhds k),
      (rate_top l).eventually (eventually_gt_atTop 0),
      eventually_rep_mk u (fun i => (d i:ℚ))] with i a r he
    have t : -ε*rate V i < log (p.abv (d i:ℚ)) := by
      change (N u d).rep i = _ at he
      rw [←he]
      exact (lt_div_iff₀ r).mp a
    rw [localDen,map_inv₀,Real.log_inv]
    exact max_le (mul_pos e r).le (by linarith only [t])

theorem select (l : Tendsto V u atTop) (s : N u d ∈ small (rate_top l))
    (b : ∀ᶠ i in u,V i ≤ d i ∧ rad (d i) ≤ B) :
    ∃ p : FinPlace ℚ,SigmaOriole.norm p V (N u d) < 1 := by
  by_contra! h
  have t := Tiny.sum (rate_top l) (places B) (fun v i => localDen ((d i:ℚ)⁻¹) v)
    (fun v _ => negligible (l:=l) s h v)
  obtain ⟨i,a,r,k,w⟩ := ((t (1/2) (by norm_num)).and
    (((rate_top l).eventually (eventually_gt_atTop 0)).and
      ((l.eventually (eventually_gt_atTop 0)).and b))).exists
  have y : rate V i ≤ 1/2 * rate V i :=
    (log_le_nat k w.1).trans ((supported w.2 (k.trans_le w.1)).trans a)
  linarith only [r,y]

#print axioms negligible
#print axioms select
end
end SigmaNightjar

/-! The place shrinking one denominator is trivial on all cross-coprime numerators. -/

namespace SigmaNightjar
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open Real (log exp)
variable {d a : ℕ → ℕ} {B J n : ℕ}

lemma rep_nat (u : Ultrafilter ℕ) (d : ℕ → ℕ) :
    ∀ᶠ i in u,(N u d).rep i=(d i:ℚ) := eventually_rep_mk _ _

lemma int_ne (h : ∀ᶠ i in u,0 < d i) : N u d ≠ 0 :=
  mk_ne_zero.mpr (h.mono fun _ v => Nat.cast_ne_zero.mpr v.ne')

lemma local_unit (l : Tendsto V u atTop) (s : N u a ∈ small (rate_top l))
    (m : ∀ᶠ i in u,p.abv (a i:ℚ)=1) : SigmaOriole.norm p V (N u a) = 1 := by
  have n := int_ne (d:=a) (u:=u) (m.mono fun i h => Nat.pos_of_ne_zero
    (by intro e;rw [e,Nat.cast_zero,map_zero] at h;exact zero_ne_one h))
  apply NNReal.eq
  rw [SigmaOriole.eval _ _ n,NNReal.coe_one,Real.exp_eq_one_iff]
  apply tendsto_nhds_unique (SigmaOriole.limit p (l:=l) s)
  apply tendsto_const_nhds.congr'
  filter_upwards [m,rep_nat u a] with i h e
  rw [SigmaOriole.loc,e,h,Real.log_one,zero_div]

lemma coprime (l : Tendsto V u atTop) (s : N u d ∈ small (rate_top l))
    (k : N u a ∈ small (rate_top l))
    (h : SigmaOriole.norm p V (N u d) < 1)
    (g : ∀ᶠ i in u,0 < d i ∧ 0 < a i ∧ (d i).Coprime (a i)) :
    SigmaOriole.norm p V (N u a) = 1 := by
  apply local_unit l k
  have t : ∀ᶠ i in u,p.abv (d i:ℚ) ≠ 1 :=
    Ultrafilter.eventually_not.mpr fun w => h.ne (local_unit l s w)
  filter_upwards [g,t] with i y w
  exact SigmaRank.unit_nat (SigmaRank.ord_strict (by exact_mod_cast y.1.ne')
    (by rw [Int.cast_natCast];exact w)) y.2.1 y.2.2

lemma block (l : Tendsto V u atTop)
    (h : ∀ᶠ i in u,0 < d i ∧ d i ≤ V i^J ∧ rad (d i) ≤ B) : Block l (N u d) := by
  refine ⟨SigmaDouble.nat_small (k:=J) l (h.mono fun _ e => e.2.1),
    int_ne (h.mono fun _ e => e.1),?_,SigmaDenominators.nat_mem l d⟩
  apply sparse_mk.mpr
  exact (Tiny.const (rate_top l) (log B)).mono
    (h.mono fun _ e => (cost_rad e.1).trans (log_le_nat (Nat.radical_pos _) e.2.2))

#print axioms rep_nat
#print axioms int_ne
#print axioms local_unit
#print axioms coprime
#print axioms block
end
end SigmaNightjar

/-! Power separation at each sample implies strict separation of real growth valuations. -/

namespace SigmaNightjar
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open Real (log exp)
variable {d a : ℕ → ℕ} {B J n : ℕ}

open SigmaChestnut (level index)

lemma expand (l : Tendsto V u atTop) (s : Block l (N u d)) (r : Block l (N u a))
    (h : ∀ᶠ i in u,0 < d i ∧ V i*d i^J ≤ a i^J) :
    value V (N u d) < value V (N u a) := by
  rw [←NNReal.coe_lt_coe,SigmaChestnut.eval V s.2.1,SigmaChestnut.eval V r.2.1,Real.exp_lt_exp]
  have g : 1 ≤ (J:ℝ)*(level V (N u a)-level V (N u d)) := by
    have lim := (SigmaChestnut.limit (l:=l) r.1 r.2.1).sub (SigmaChestnut.limit (l:=l) s.1 s.2.1)
    apply ge_of_tendsto (lim.const_mul (J:ℝ))
    filter_upwards [h,rep_nat u a,rep_nat u d,l.eventually (eventually_gt_atTop 0),
      (rate_top l).eventually (eventually_gt_atTop 0)] with i e y z g m
    have dp := e.1
    have k := log_le_nat (Nat.mul_pos g (pow_pos dp J)) e.2
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow] at k
    simp only [index,y,z,Rat.cast_natCast,←sub_div,←mul_div_assoc]
    rw [one_le_div m]
    unfold rate
    linarith only [k]
  exact sub_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le g) (by positivity))

lemma real_pos (s : x ∈ small (rate_top l)) (h : ∀ᶠ i in u,1 ≤ x.rep i) :
    1 ≤ value V x := by
  have n : x ≠ 0 := by
    have e : ∀ᶠ i in u,x.rep i ≠ 0 := h.mono fun _ v => (zero_lt_one.trans_le v).ne'
    simpa only [mk_rep] using mk_ne_zero.mpr e
  rw [← NNReal.coe_le_coe,NNReal.coe_one,SigmaChestnut.eval V n,Real.one_le_exp_iff]
  apply ge_of_tendsto (SigmaChestnut.limit (l:=l) s n)
  filter_upwards [h,(rate_top l).eventually (eventually_ge_atTop 0)] with i f g
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast f)) g

#print axioms expand
#print axioms real_pos
end
end SigmaNightjar

/-! A recurrent strict contraction suffices even when other letters preserve the local value. -/

namespace SigmaNightjar
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)

lemma recurrent [Finite I] (j : ℕ → I) : ∃ i,∀ n,∃ m ≥ n,j m=i := by
  by_contra! h
  choose k hk using h
  have e : ∀ᶠ n in atTop,∀ i,j n ≠ i :=
    eventually_all.mpr (fun i => (eventually_ge_atTop (k i)).mono fun _ v => hk i _ v)
  obtain ⟨n,t⟩ := e.exists
  exact t (j n) rfl

lemma decay {f : ℕ → ℝ≥0} {g : I → ℝ≥0} {i : I}
    (r : ∀ n,∃ m ≥ n,j m=i) (k : f 0=1)
    (l : ∀ i,g i ≤ 1) (t : g i < 1) (h : ∀ n,f (n+1)=f n*g (j n)) :
    ∀ δ : ℝ≥0,0 < δ → ∀ᶠ n in atTop,f n < δ := by
  have a : Antitone f := antitone_nat_of_succ_le fun n =>
    (h n).trans_le (mul_le_of_le_one_right zero_le (l _))
  have b (m : ℕ) : ∃ n,f n ≤ g i^m := by
    induction m with
    | zero => exact ⟨0,by rw [k,pow_zero]⟩
    | succ m ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨w,p,e⟩ := r n
      refine ⟨w+1,?_⟩
      rw [h,e,pow_succ]
      exact mul_le_mul' ((a p).trans hn) le_rfl
  intro δ d
  obtain ⟨m,y⟩ := exists_pow_lt_of_lt_one d t
  obtain ⟨n,hn⟩ := b m
  exact (eventually_ge_atTop n).mono fun _ v => ((a v).trans hn).trans_lt y

def pre (j : ℕ → I) (D A : I → U u) (n : ℕ) :=
  ∏ i ∈ range n,D (j i)/A (j i)

lemma cross {D A : I → U u} (a : ∀ i,A i ≠ 0) (j : ℕ → I) (n : ℕ) :
    pre j D A (n+1)*A (j n)=pre j D A n*D (j n) := by
  rw [pre,prod_range_succ,mul_assoc,div_mul_cancel₀ _ (a _)]
  rfl

lemma falls {D A : I → U u} {i : I}
    (r : ∀ n,∃ m ≥ n,j m=i) (h : ∀ n,pre j D A n ∈ small (rate_top l))
    (a : ∀ i,A i ∈ small (rate_top l)) (na : ∀ i,A i ≠ 0)
    (d : ∀ i,D i ∈ small (rate_top l))
    (w : U u → ℝ≥0) (e : w 1=1)
    (b : ∀ x ∈ small (rate_top l),∀ y ∈ small (rate_top l),w (x*y)=w x*w y)
    (k : ∀ i,w (A i) ≠ 0) (q : ∀ i,w (D i) ≤ w (A i)) (t : w (D i) < w (A i)) :
    Falls w (pre j D A) := by
  have p (i) := pos_iff_ne_zero.mpr (k i)
  refine decay (f:=fun n => w (pre j D A n)) (g:=fun i => w (D i)/w (A i)) r
    (by simp [pre,e]) (fun i => (div_le_one (p i)).mpr (q i))
    ((div_lt_one (p i)).mpr t) ?_
  intro n
  rw [←mul_div_assoc,eq_div_iff (k _),←b _ (h _) _ (a _),←b _ (h _) _ (d _),cross na]

#print axioms recurrent
#print axioms decay
#print axioms cross
#print axioms falls
end
end SigmaNightjar

/-! Nonnegative rational representatives keep the normalized affine sums away from zero at infinity. -/

namespace SigmaNightjar
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
variable {D A Y : I → U u} {X : ℕ → U u} {y : U u}

def Pos (x : U u) := ∀ᶠ i in u,0 ≤ x.rep i
def Big (x : U u) := ∀ᶠ i in u,1 ≤ x.rep i

lemma Pos.nat (d : ℕ → ℕ) : Pos (N u d) :=
  (rep_nat u d).mono fun _ e => e.symm ▸ Nat.cast_nonneg _

lemma Pos.mul (a : Pos x) (b : Pos y) : Pos (x*y) := by
  filter_upwards [a,b,SigmaRelativeBudget.rep_mul x y] with i p q e
  exact e.symm ▸ mul_nonneg p q

lemma Pos.div (a : Pos x) (b : Pos y) : Pos (x/y) := by
  have e : ∀ᶠ i in u,(x/y).rep i=x.rep i/y.rep i :=
    ratio_eval (RingHom.id _) x y
  filter_upwards [a,b,e] with i p q e
  exact e.symm ▸ div_nonneg p q

lemma Big.add (a : Big x) (b : Pos y) : Big (x+y) := by
  have e : ∀ᶠ i in u,x.rep i+y.rep i=(x+y).rep i := by
    apply mk_eq_iff.mp
    conv_rhs => rw [←mk_rep x,←mk_rep y,←map_add]
    rfl
  filter_upwards [a,b,e] with i p q e
  exact e ▸ (p.trans (le_add_of_nonneg_right q))

lemma pre_pos (d : ∀ i,Pos (D i)) (a : ∀ i,Pos (A i)) (j : ℕ → I) (n : ℕ) :
    Pos (pre j D A n) := by
  induction n with
  | zero =>
    simp only [pre,range_zero,prod_empty]
    filter_upwards [SigmaWalnut.nat (u:=u) 1] with i e
    simp only [Nat.cast_one] at e
    rw [←e]
    exact zero_le_one
  | succ n ih =>
    rw [pre,prod_range_succ]
    exact ih.mul ((d _).div (a _))

def tag (j : ℕ → I) : ℕ → Option I
  | 0 => none
  | n+1 => some (j n)

def terms (x : U u) (D Y : I → U u) : Option I → U u
  | none => x
  | some i => Y i/D i

lemma large (h : Big x) (d : ∀ i,Pos (D i)) (a : ∀ i,Pos (A i)) (b : ∀ i,Pos (Y i))
    (j : ℕ → I) (n : ℕ) :
    Big (sums (fun k => pre j D A k*terms x D Y (tag j k)) (n+1)) := by
  induction n with
  | zero => simpa [sums,pre,tag,terms] using h
  | succ n ih =>
    rw [sums,sum_range_succ,tag,terms]
    exact ih.add ((pre_pos d a j _).mul ((b _).div (d _)))

#print axioms Pos.nat
#print axioms Pos.mul
#print axioms Pos.div
#print axioms Big.add
#print axioms pre_pos
#print axioms large
end
end SigmaNightjar

/-! The successive inverse slopes are sparse elements of the same finitely generated field. -/

namespace SigmaNightjar
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
variable {D A Y : I → U u} {X : ℕ → U u} {y : U u}

lemma pre_field (j : ℕ → I) (D A : I → U u) (n : ℕ) :
    pre j D A n ∈ adjoin ℚ (Set.range D ∪ Set.range A) := by
  apply prod_mem
  intro i _
  exact div_mem (subset_adjoin _ _ (Or.inl (Set.mem_range_self _)))
    (subset_adjoin _ _ (Or.inr (Set.mem_range_self _)))

lemma pre_small (d : ∀ i,Block l (D i)) (a : ∀ i,Block l (A i)) (j : ℕ → I) (n : ℕ) :
    pre j D A n ∈ small (rate_top l) :=
  prod_mem fun i _ => div_mem (d (j i)).1 (a (j i)).1

lemma pre_sparse (d : ∀ i,Block l (D i)) (a : ∀ i,Block l (A i)) (j : ℕ → I) (n : ℕ) :
    pre j D A n ≠ 0 ∧ Sparse u (rate V) (pre j D A n) := by
  induction n with
  | zero =>
    simp only [pre,range_zero,prod_empty]
    exact ⟨one_ne_zero,sparse_of_little (rate_top l) (one_mem _) one_ne_zero⟩
  | succ n ih =>
    rw [pre,prod_range_succ]
    have p := d (j n)
    have q := a (j n)
    have w := div_ne_zero p.2.1 q.2.1
    exact ⟨mul_ne_zero ih.1 w,times ih.1 w ih.2 (divide p.2.1 q.2.1 p.2.2.1 q.2.2.1)⟩

lemma telescope (d : ∀ i,D i ≠ 0) (a : ∀ i,A i ≠ 0)
    (h : ∀ n,D (j n)*X (n+1)=A (j n)*X n+Y (j n)) (n : ℕ) :
    sums (fun k => pre j D A k*terms (X 0) D Y (tag j k)) (n+1)=pre j D A n*X n := by
  induction n with
  | zero => simp [sums,pre,tag,terms]
  | succ n ih =>
    rw [sums,sum_range_succ,tag,terms]
    unfold sums at ih
    rw [ih]
    apply mul_right_cancel₀ (d (j n))
    rw [add_mul,mul_assoc (pre j D A (n+1)),div_mul_cancel₀ _ (d _),
      mul_assoc (pre j D A (n+1)),mul_comm (X _),h,mul_add,←mul_assoc,
      cross a]
    ring

#print axioms pre_field
#print axioms pre_small
#print axioms pre_sparse
#print axioms telescope
end
end SigmaNightjar

/-! Integrality of every endpoint forces vanishing at one prime, and the comparison contradicts positivity. -/

namespace SigmaNightjar
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
variable {D A Y : I → U u} {X : ℕ → U u} {y : U u}

lemma regular_le (l : Tendsto V u atTop) (p : FinPlace ℚ)
    (s : x ∈ small (rate_top l)) (r : x ∈ regular l) : SigmaOriole.norm p V x ≤ 1 := by
  rw [← SigmaOriole.unit_size]
  refine SigmaOriole.bound (l:=l) s ?_
  exact Tiny.mono (SigmaOriole.whole_iff.mp r) (.of_forall fun i => by
    rw [zero_mul,sub_zero]
    exact SigmaOriole.upper p _)

lemma at_prime (d : ∀ i,Block l (D i)) (a : ∀ i,Block l (A i))
    (s : ∀ n,X n ∈ small (rate_top l)) (m : ∀ n,X n ∈ regular l)
    (h : ∀ n,D (j n)*X (n+1)=A (j n)*X n+Y (j n))
    (v : Falls (SigmaOriole.norm p V) (pre j D A)) :
    Falls (SigmaOriole.norm p V) (sums (fun k => pre j D A k*terms (X 0) D Y (tag j k))) := by
  intro δ e
  obtain ⟨n,b⟩ := eventually_atTop.1 (v δ e)
  filter_upwards [eventually_ge_atTop (n+1)] with i hi
  obtain _|i := i
  · omega
  rw [telescope (fun i => (d i).2.1) (fun i => (a i).2.1) h,
    SigmaOriole.mul p (l:=l) (pre_small d a j i) (s i)]
  exact (mul_le_of_le_one_right zero_le (regular_le l p (s i) (m i))).trans_lt (b i (by omega))

lemma contradiction [Finite I] (d : ∀ i,Block l (D i)) (a : ∀ i,Block l (A i))
    (s : ∀ n,X n ∈ small (rate_top l)) (m : ∀ n,X n ∈ regular l)
    (b : ∀ i,Y i ∈ small (rate_top l))
    (o : Big (X 0)) (d₀ : ∀ i,Pos (D i)) (a₀ : ∀ i,Pos (A i)) (y₀ : ∀ i,Pos (Y i))
    (h : ∀ n,D (j n)*X (n+1)=A (j n)*X n+Y (j n))
    (v : Falls (SigmaOriole.norm p V) (pre j D A)) (w : Falls (value V) (pre j D A)) :
    False := by
  have q : ∀ x ∈ Set.range D ∪ Set.range A,Block l x := by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact d i
    exact a i
  have k : ∀ i,terms (X 0) D Y i ∈ small (rate_top l) := by
    rintro (_|i)
    · exact s 0
    exact div_mem (b _) (d _).1
  have t := compare l ((Set.finite_range D).union (Set.finite_range A)) q
    (pre_field j D A) (pre_sparse d a j) k w (at_prime d a s m h v)
  obtain ⟨n,e⟩ := eventually_atTop.1 (t 1 zero_lt_one)
  have g := e (n+1) (Nat.le_succ _)
  exact g.not_ge (real_pos (l:=l)
    (sum_mem (fun i _ => mul_mem (pre_small d a j i) (k _))) (large o d₀ a₀ y₀ j n))

#print axioms regular_le
#print axioms at_prime
#print axioms contradiction
end
end SigmaNightjar

/-! Constant-size alphabets of expanding finite-place contractions admit no infinite regular trajectory. -/

namespace SigmaNightjar
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open scoped NNReal Classical Topology
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular mem_regular)
open SigmaPlume IntermediateField
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {x t : U u} {p : FinPlace ℚ} {S : Set (U u)}
variable {I : Type} {j : ℕ → I} {c : I → U u} {Z : ℕ → U u}
open SigmaOriole (padic arch ringOf)
open SigmaChestnut (value)
variable {D A Y : I → U u} {X : ℕ → U u} {y : U u}

lemma chain [Finite I] (d : ∀ i,Block l (D i)) (a : ∀ i,Block l (A i))
    (b : ∀ i,Y i ∈ small (rate_top l)) (f : X 0 ∈ small (rate_top l))
    (m : ∀ n,X n ∈ regular l) (o : Big (X 0))
    (d₀ : ∀ i,Pos (D i)) (a₀ : ∀ i,Pos (A i)) (y₀ : ∀ i,Pos (Y i))
    (h : ∀ n,D (j n)*X (n+1)=A (j n)*X n+Y (j n))
    (expansion : ∀ i,value V (D i) < value V (A i))
    (shrinks : ∀ i,∃ p : FinPlace ℚ, SigmaOriole.norm p V (D i) < 1 ∧
      ∀ k,SigmaOriole.norm p V (A k)=1) : False := by
  have sx (n) : X n ∈ small (rate_top l) := by
    induction n with
    | zero => exact f
    | succ n ih =>
      have u := congrArg (fun z => z/D (j n)) (h n)
      rw [mul_div_cancel_left₀ _ (d _).2.1] at u
      rw [u]
      exact div_mem (add_mem (mul_mem (a _).1 ih) (b _)) (d _).1
  obtain ⟨i,r⟩ := recurrent j
  obtain ⟨p,q,g⟩ := shrinks i
  refine contradiction d a sx m b o d₀ a₀ y₀ h (p:=p) ?_ ?_
  · refine falls (l:=l) r (pre_small d a j) (fun i => (a i).1) (fun i => (a i).2.1)
      (fun i => (d i).1) _ (SigmaOriole.one p l)
      (fun _ vx _ vy => SigmaOriole.mul p (l:=l) vx vy) ?_ ?_ ?_
    · exact fun t => (g t).trans_ne one_ne_zero
    · exact fun t => (regular_le l p (d t).1 (d t).2.2.2).trans_eq (g t).symm
    · exact q.trans_eq (g i).symm
  · exact falls (l:=l) r (pre_small d a j) (fun i => (a i).1) (fun i => (a i).2.1)
      (fun i => (d i).1) _ (SigmaChestnut.one l)
      (fun _ vx _ vy => SigmaChestnut.mul (l:=l) vx vy)
      (fun t => (zero_le.trans_lt (expansion t)).ne') (fun t => (expansion t).le) (expansion i)

#print axioms chain
end
end SigmaNightjar
