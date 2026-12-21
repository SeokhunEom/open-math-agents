import SigmaNightjarPaper

/-! Two-place comparison for arbitrary sequences of bounded-height sparse rational weights. -/

/-! Read an ambient derivation in the logarithmic coordinates of any finite submodel. -/

namespace SigmaMagpie
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}
open KaehlerDifferential SigmaOriole
variable {a : I → E} {b : Basis I E Ω[E⁄ℚ]}

lemma local_expansion [Fintype I] (P : Derivation ℚ K K)
    (h : ∀ i,dlog ℚ (a i) = b i) (y : E) :
    P y.val = ∑ i,(part b i y : K) * (P (a i).val / (a i).val) := by
  let Q : Derivation ℚ E K := P.compAlgebraMap E
  let L := Q.liftKaehlerDifferential
  change Q y = _
  rw [← Q.liftKaehlerDifferential_comp_D, ← b.sum_repr (D ℚ E y),map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, ← h,dlog,map_smul,Q.liftKaehlerDifferential_comp_D]
  change _ * ((↑((a i)⁻¹) : K) * P (a i).val) = _
  rw [IntermediateField.coe_inv,mul_comm _ (P _),← div_eq_mul_inv]
  rfl

lemma distinct (h : ∀ i,dlog ℚ (a i)=b i) :
    Function.Injective (fun i => (a i : K)) := by
  intro i j e
  apply b.injective
  rw [←h,←h,show a i = a j from Subtype.ext e]

lemma nonzero (h : ∀ i,dlog ℚ (a i)=b i) (i : I) : a i ≠ 0 := by
  intro e
  apply b.ne_zero i
  rw [←h,e,dlog,inv_zero,zero_smul]

#print axioms local_expansion
#print axioms distinct
#print axioms nonzero
end
end SigmaMagpie

/-! Every algebraic dependence is witnessed by a finite set of generators. -/

namespace SigmaMagpie
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}
open KaehlerDifferential SigmaOriole
variable {a : I → E} {b : Basis I E Ω[E⁄ℚ]}

lemma witness {L : Type} [Field L] [Algebra L K] [CharZero L]
    (h : IsAlgebraic (adjoin L S) x) :
    ∃ T ⊆ S, T.Finite ∧ IsAlgebraic (adjoin L T) x := by
  have d := mem_dSpan.mpr (mem_acl.mpr h)
  obtain ⟨s,hs,e⟩ := Submodule.mem_span_finite_of_mem_span d
  have ex : ∀ z : s, ∃ y ∈ S, D L K y = z.val := fun z => hs z.property
  choose y hy eq using ex
  refine ⟨Set.range y,Set.range_subset_iff.mpr hy,Set.finite_range _,
    mem_acl.mp (mem_dSpan.mp (Submodule.span_mono ?_ e))⟩
  intro z hz
  exact ⟨y ⟨z,hz⟩,Set.mem_range_self _,eq ⟨z,hz⟩⟩

theorem frame (h : IsAlgebraic (adjoin ℚ S) x) :
    ∃ (E : IntermediateField ℚ K) (_ : Algebra.EssFiniteType ℚ E)
      (y : E) (J : Type) (_ : Fintype J) (a : J → E) (b : Basis J E Ω[E⁄ℚ]),
      y.val=x ∧ (∀ i,(a i).val ∈ S) ∧ (∀ i,dlog ℚ (a i)=b i) := by
  obtain ⟨T,s,f,k⟩ := witness h
  let E := adjoin ℚ (insert x T)
  have : Algebra.EssFiniteType ℚ E :=
    IntermediateField.essFiniteType_iff.mpr (fg_adjoin_of_finite (f.insert x))
  have g : T ⊆ (E : Set K) := (Set.subset_insert x T).trans (subset_adjoin _ _)
  have e : E ≤ (adjoin ℚ T).acl :=
    adjoin_le_iff.mpr (Set.insert_subset (mem_acl.mpr k)
      (fun _ ht => (adjoin ℚ T).le_acl (subset_adjoin _ _ ht)))
  have r : dSpan ℚ (pull E T) = ⊤ := by
    rw [dSpan_eq_top,eq_top_iff]
    exact fun z _ => mem_acl.mpr (algebraic g e z)
  obtain ⟨J,u,a,b,j,w,_⟩ := marked (Set.empty_subset _) r
  exact ⟨E,inferInstance,⟨x,subset_adjoin _ _ (Set.mem_insert x T)⟩,J,u,a,b,
    rfl,fun i => s (j i),w⟩

#print axioms witness
#print axioms frame
end
end SigmaMagpie

/-! A finite set of exceptions pays for every injective list, independently of its length. -/

namespace SigmaMagpie
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}
open KaehlerDifferential SigmaOriole
variable {a : I → E} {b : Basis I E Ω[E⁄ℚ]}

variable {A : Type}

lemma charge [Fintype I] (s : Finset A) (f : I → A) (h : Function.Injective f)
    (c : A → ℝ) (n : ∀ x,0 ≤ c x) :
    (∑ i, if f i ∈ s then c (f i) else 0) ≤ ∑ x ∈ s,c x := by
  rw [← sum_filter,← sum_image (f:=c) h.injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => n x)
  intro y hy
  obtain ⟨i,w,rfl⟩ := mem_image.mp hy
  exact (mem_filter.mp w).2

omit [CharZero K] in
lemma allowance (M : Model (rate V) φ) (s : Finset K) :
    ∃ C : ℝ, ∀ (J : Type) [Fintype J] (f : J → K), Function.Injective f →
    (∀ i,f i ≠ 0) → (∀ i,f i ∈ Pool (rate V) φ ∨ f i ∈ s) →
    Tiny u (rate V) (fun n => (∑ i,cost ((φ (f i)).rep n))-C*rate V n) := by
  choose g hg using fun x => mem_bddHeight.mp (M.ht x)
  let c : K → ℝ := fun x => max 0 (2*g x)
  have q := M.lim.eventually (eventually_ge_atTop 0)
  refine ⟨∑ x ∈ s,c x,?_⟩
  intro J _ f h e k
  let d : J → ℝ := fun i => if f i ∈ s then c (f i) else 0
  have m : (∑ i,d i) ≤ ∑ x ∈ s,c x := charge s f h c (fun _ => le_max_left ..)
  have w (i : J) : Tiny u (rate V)
      (fun n => cost ((φ (f i)).rep n)-d i*rate V n) := by
    by_cases a : f i ∈ s
    · apply (Tiny.const M.lim 0).mono
      filter_upwards [q,hg (f i), ne_rep ((map_ne_zero φ).mpr (e i))] with n t y z
      rw [sub_nonpos]
      have r : cost ((φ (f i)).rep n) ≤ 2*height ((φ (f i)).rep n) := by
        simpa only [pow_one] using cost_pow z 1
      refine (r.trans (mul_le_mul_of_nonneg_left y (by norm_num))).trans ?_
      rw [← mul_assoc,show d i = c (f i) from ite_eq_left a]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) t
    · simpa only [Sparse,d,ite_eq_right a,zero_mul,sub_zero] using (k i |>.resolve_right a).2
  refine (Tiny.sum M.lim univ _ (fun i _ => w i)).mono ?_
  filter_upwards [q] with n t
  rw [sum_sub_distrib,← sum_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right m t) _

#print axioms charge
#print axioms allowance
end
end SigmaMagpie

/-! Finite-place boundedness holds for derivations killing the sparse generators. -/

namespace SigmaMagpie
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}
open KaehlerDifferential SigmaOriole
variable {a : I → E} {b : Basis I E Ω[E⁄ℚ]}

abbrev cutModel (E : IntermediateField ℚ K) (M : Model (rate V) φ) :
    Model (rate V) (φ.comp E.val.toRingHom) :=
  ⟨M.lim,fun z => M.ht z.val⟩

set_option maxHeartbeats 550000 in
theorem vertical (p : FinPlace ℚ) (l : Tendsto V u atTop) (M : Model (rate V) φ)
    (s : Finset K) (h : ∀ x : K,IsAlgebraic (adjoin ℚ (S ∪ ↑s)) x)
    (e : S ⊆ Pool (rate V) φ) (P : Derivation ℚ K K) (d : ∀ x ∈ S,P x=0) :
    ∃ R : ℝ≥0,∀ x,padic p l M (P x) ≤ R*padic p l M x := by
  obtain ⟨C,g⟩ := allowance M s
  let v := padic p l M
  let A := ∑ x ∈ s,v (P x/x)
  have r (x : K) (hx : x ∈ S ∪ (s:Set K)) : v (P x/x) ≤ A := by
    rcases hx with t|t
    · rw [d _ t,zero_div,map_zero]; exact zero_le
    exact single_le_sum (f:=fun y => v (P y/y)) (fun _ _ => zero_le) t
  refine ⟨upperSize C * A,?_⟩
  intro x
  obtain ⟨E,_,y,J,_,a,b,rfl,u,k⟩ := frame (h x)
  let N := cutModel E M
  have n := nonzero k
  have z (i : J) : (a i).val ≠ 0 := fun f => n i (Subtype.ext f)
  have m := g J _ (distinct k) z (fun i => (u i).imp_left (fun t => e t))
  rw [local_expansion P k,mul_right_comm]
  refine v.map_sum_le fun i _ => ?_
  rw [map_mul]
  exact mul_le_mul' (coordinate (l:=l) p N n k m i y) (r _ (u i))

#print axioms cutModel
#print axioms vertical
end
end SigmaMagpie

/-! Independent eigenvalues separate constants with infinitely many coordinates. -/

namespace SigmaMagpie
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}
open KaehlerDifferential SigmaOriole
variable {a : I → E} {b : Basis I E Ω[E⁄ℚ]}
open SigmaSparrow
variable {C F : IntermediateField ℚ K} {z r : I → K} {P : Derivation ℚ K K}

lemma many (I : Type) [Countable I] (h : t ∈ E) (s : Transcendental ℚ t) :
    ∃ a : I → K, (∀ i, a i ∈ E) ∧ LinearIndependent ℚ a := by
  obtain ⟨n,f⟩ := Countable.exists_injective_nat I
  let j : I → ℚ := fun i => (n i:ℚ)
  have g : Function.Injective j := (Nat.cast_injective (R:=ℚ)).comp f
  exact ⟨_,fun i => inv_mem (sub_mem h (E.algebraMap_mem (j i))),
    s.linearIndependent_sub_inv.comp j g⟩

lemma independent (hn : ∀ i,z i ≠ 0) (h : ∀ i,r i ∈ E)
    (l : LinearIndependent ℚ r) (f : ∀ x ∈ E,P x=0)
    (e : ∀ i,P (z i)=r i*z i) : AlgebraicIndependent E z := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  let _ := hs.fintype
  exact SigmaLark.free (fun i : s => hn i.val) (fun i => h i.val)
    (l.comp Subtype.val Subtype.val_injective) f (fun i => e i.val)

theorem kernel (hn : ∀ i, z i ≠ 0) (h : ∀ i, r i ∈ C)
    (l : LinearIndependent ℚ r) (f : ∀ y ∈ C, P y=0)
    (e : ∀ i, P (z i)=r i*z i)
    (q : dSpan ℚ (C : Set K) ⊔ dSpan ℚ (Set.range z) = ⊤)
    (k : P x = 0) : IsAlgebraic C x := by
  let E := adjoin ℚ (insert x (C : Set K))
  have i : (C : Set K) ⊆ (E : Set K) :=
    (Set.subset_insert x _).trans (subset_adjoin _ _)
  have p : ∀ y ∈ E, P y=0 := by
    apply fix_adjoin
    rintro y (rfl|g)
    · exact k
    · exact f _ g
  have dis := (ai_field_iff.mp (independent hn (fun j => i (h j)) l p e)).2
  have m : KaehlerDifferential.D ℚ K x ∈ dSpan ℚ (E : Set K) :=
    D_mem_dSpan (subset_adjoin _ _ (Set.mem_insert _ _))
  obtain ⟨u,hu,w,hw,r⟩ := Submodule.mem_sup.mp
    (show KaehlerDifferential.D ℚ K x ∈ dSpan ℚ (C : Set K) ⊔ dSpan ℚ (Set.range z)
      from q.symm ▸ Submodule.mem_top)
  have g : w ∈ dSpan ℚ (E : Set K) := by
    rw [← r] at m
    exact (add_mem_cancel_left (dSpan_mono i hu)).mp m
  have b := Submodule.disjoint_def.mp dis w hw g
  rw [b,add_zero] at r
  exact mem_acl.mp (mem_dSpan_field.mp (r ▸ hu))

#print axioms many
#print axioms independent
#print axioms kernel
end
end SigmaMagpie

/-! A spanning set of sparse elements contains a transcendence basis over any intermediate field. -/

namespace SigmaMagpie
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}
open KaehlerDifferential SigmaOriole
variable {a : I → E} {b : Basis I E Ω[E⁄ℚ]}
open SigmaSparrow
variable {C F : IntermediateField ℚ K} {z r : I → K} {P : Derivation ℚ K K}

lemma axes (C : IntermediateField ℚ K) (h : dSpan ℚ S=⊤) :
    ∃ T ⊆ S, IsTranscendenceBasis C ((↑) : T → K) := by
  have m : dSpan C S=⊤ := by
    rw [←map_dSpan C S,h,←dSpan_univ ℚ,map_dSpan,dSpan_univ]
  have : Algebra.IsAlgebraic (Algebra.adjoin C S) K := by
    constructor
    intro x
    apply IntermediateField.isAlgebraic_adjoin_iff.mp
    apply mem_acl.mp
    rw [dSpan_eq_top.mp m]
    exact mem_top
  exact exists_isTranscendenceBasis_subset S

lemma full (h : IsTranscendenceBasis C z) :
    dSpan ℚ (C:Set K) ⊔ dSpan ℚ (Set.range z)=⊤ := by
  have m : dSpan C (Set.range z)=⊤ := by
    rw [dSpan_range]
    exact (tb_iff_li_span.mp h).2
  rw [sup_comm,←comap_dSpan,m,Submodule.comap_top]

lemma systems {T : Set K} (h : IsTranscendenceBasis (adjoin ℚ S) z)
    (e : T = S ∪ Set.range z) (x : K) : IsAlgebraic (adjoin ℚ T) x := by
  have u : dSpan ℚ T = ⊤ := by
    rw [e,dSpan_union,←dSpan_adjoin ℚ S]
    exact full h
  exact mem_acl.mp ((dSpan_eq_top.mp u).symm ▸ (show x ∈ (⊤:IntermediateField ℚ K) from mem_top))

#print axioms axes
#print axioms full
#print axioms systems
end
end SigmaMagpie

/-! Finite restrictions show that the field generated by all neutral sparse elements is flat. -/

namespace SigmaMagpie
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}
open KaehlerDifferential SigmaOriole
variable {a : I → E} {b : Basis I E Ω[E⁄ℚ]}
open SigmaSparrow
variable {C F : IntermediateField ℚ K} {z r : I → K} {P : Derivation ℚ K K}

def neutral (l : Tendsto V u atTop) (M : Model (rate V) φ) :=
  {x ∈ Pool (rate V) φ | arch l M x=1}

lemma spans (T : Set E) (m : ∀ i,a i ∈ T) (h : ∀ i,dlog ℚ (a i)=b i) :
    dSpan ℚ T=⊤ := by
  apply top_unique
  rw [←b.span_eq,Submodule.span_le,←span_dlog_eq]
  rintro _ ⟨i,rfl⟩
  rw [←h]
  exact Submodule.subset_span (Set.mem_image_of_mem _ (m i))

lemma neutral_base [Algebra.EssFiniteType ℚ K] (M : Model (rate V) φ)
    (gen : dSpan ℚ (neutral l M)=⊤) (n : x ≠ 0) : arch l M x=1 := by
  let v := arch l M
  have s : neutral l M ⊆ Pool (rate V) φ := fun _ h => h.1
  have g : dSpan ℚ (Pool (rate V) φ)=⊤ := top_unique (gen.ge.trans (dSpan_mono s))
  have m := pool M
  have a := real_mild (l:=l) M
  have k : Flat v (adjoin ℚ (neutral l M)).toSubfield := by
    refine flat a.base (fun x hx y hy e => ?_) (fun _ hx => hx.2)
      ⟨m.small (one_mem _) one_ne_zero,map_one v⟩ ?_
    · obtain ⟨P,r,f,q,j,d⟩ := SigmaLark.split M a g x hx.1 y hy.1 e
      exact ⟨P,r,f,q,fun _ h => j _ h.1,d⟩
    exact fun {_ _} h e => ⟨m.mul h.1 e.1,by rw [map_mul,h.2,e.2,one_mul]⟩
  have al : IsAlgebraic (adjoin ℚ (neutral l M)) x := by
    rw [←mem_acl,dSpan_eq_top.mp gen]
    exact mem_top
  exact algebraic_flat (fun z e => k _ z.property (Subtype.coe_ne_coe.mpr e)) al n

theorem neutral_flat (l : Tendsto V u atTop) (M : Model (rate V) φ) :
    Flat (arch l M) (adjoin ℚ (neutral l M)).toSubfield := by
  intro x h n
  have u : IsAlgebraic (adjoin ℚ (neutral l M)) x :=
    mem_acl.mp ((adjoin ℚ (neutral l M)).le_acl h)
  obtain ⟨E,_,y,J,_,a,b,rfl,e,k⟩ := frame u
  let N := cutModel E M
  exact neutral_base (l:=l) N
    (spans _ (fun i => ⟨pool_pull E (e i).1,(e i).2⟩) k)
    (fun m : y=0 => n (congrArg Subtype.val m))

#print axioms spans
#print axioms neutral_base
#print axioms neutral_flat
end
end SigmaMagpie

/-! Assign independent negligible rates to a countable set of nonneutral directions. -/

namespace SigmaMagpie
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}
open KaehlerDifferential SigmaOriole
variable {a : I → E} {b : Basis I E Ω[E⁄ℚ]}
open SigmaSparrow
variable {C F : IntermediateField ℚ K} {z r : I → K} {P : Derivation ℚ K K}

lemma small_neutral (l : Tendsto V u atTop) (M : Model (rate V) φ) :
    M.L ≤ adjoin ℚ (neutral l M) := by
  intro x h
  by_cases n : x=0
  · rw [n]; exact zero_mem _
  exact subset_adjoin _ _ ⟨(pool M).small h n,
    SigmaChestnut.constant (l:=l) (M.mem_L.mp h) ((map_ne_zero φ).mpr n)⟩

theorem motion (l : Tendsto V u atTop) (M : Model (rate V) φ)
    (d : S.Countable) (s : S ⊆ Pool (rate V) φ) (g : dSpan ℚ S=⊤)
    (ht : t ∈ M.L) (tr : Transcendental ℚ t) :
    ∃ (P : Derivation ℚ K K) (G : Set K), G ⊆ Pool (rate V) φ ∧
      Fixed P (adjoin ℚ (neutral l M)).toSubfield ∧
      (∀ x,P x=0 → IsAlgebraic (adjoin ℚ (neutral l M)) x) ∧
      (∀ x ∈ G,P x/x ∈ M.L) ∧ (∀ x : K,IsAlgebraic (adjoin ℚ G) x) := by
  let C := adjoin ℚ (neutral l M)
  obtain ⟨T,e,b⟩ := axes C g
  have : Countable T := (d.mono e).to_subtype
  obtain ⟨a,m,k⟩ := many T ht tr
  obtain ⟨Q,h⟩ := exists_derivation b.1 (fun i => a i*i.val)
  let P := Q.restrictScalars ℚ
  have f (x) (hx : x ∈ C) : P x=0 := Q.map_algebraMap ⟨x,hx⟩
  have y (i : T) : P i.val=a i*i.val := h i
  have n (i : T) : i.val ≠ 0 := (s (e i.property)).1
  refine ⟨P,neutral l M ∪ Set.range ((↑) : T → K),?_,f,
    fun _ => kernel n (fun i => small_neutral l M (m i)) k f y (full b),?_,systems b rfl⟩
  · rintro _ (w|⟨i,rfl⟩)
    · exact w.1
    exact s (e i.property)
  rintro x (w|⟨i,rfl⟩)
  · rw [f x (subset_adjoin _ _ w),zero_div];exact zero_mem _
  rw [y,mul_div_cancel_right₀ _ (n i)]
  exact m i

#print axioms small_neutral
#print axioms motion
end
end SigmaMagpie

/-! The same derivation is bounded at both places and preserves the integral ring. -/

namespace SigmaMagpie
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}
open KaehlerDifferential SigmaOriole
variable {a : I → E} {b : Basis I E Ω[E⁄ℚ]}
open SigmaSparrow
variable {C F : IntermediateField ℚ K} {z r : I → K} {P : Derivation ℚ K K}

lemma little_whole (l : Tendsto V u atTop) (M : Model (rate V) φ)
    (h : x ∈ M.L) : x ∈ ringOf l φ :=
  (whole_iff (l:=l)).mpr (whole_little M.lim (M.mem_L.mp h))

lemma little_flat (l : Tendsto V u atTop) (M : Model (rate V) φ) :
    Flat (arch l M) M.L.toSubfield :=
  fun _ h n => SigmaChestnut.constant (l:=l) (M.mem_L.mp h) ((map_ne_zero φ).mpr n)

set_option maxHeartbeats 650000 in
theorem transfer (p : FinPlace ℚ) (l : Tendsto V u atTop) (M : Model (rate V) φ)
    (s : S ⊆ Pool (rate V) φ) (d : ∀ x ∈ S,P x/x ∈ M.L)
    (g : IsAlgebraic (adjoin ℚ S) x) :
    arch l M (P x) ≤ arch l M x ∧ padic p l M (P x) ≤ padic p l M x ∧
    (x ∈ ringOf l φ → P x ∈ ringOf l φ) ∧
    (x ∈ Pool (rate V) φ → Eigen P M.L.toSubfield x) := by
  obtain ⟨E,_,y,J,_,a,b,rfl,u,k⟩ := frame g
  let N := cutModel E M
  let A : J → K := fun i => P (a i).val/(a i).val
  have w (i : J) : A i ∈ M.L := d _ (u i)
  have B : LogBasis (rate V) (φ.comp E.val.toRingHom) b :=
    ⟨a,nonzero k,fun i => (s (u i)).2,k⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [local_expansion P k]
    refine (arch l M).map_sum_le fun i _ => ?_
    rw [mul_comm]
    exact ((little_flat l M).scale (⟨A i,w i⟩:M.L.toSubfield) _).trans
      ((real_mild (l:=l) N).part_le b B i y)
  · rw [local_expansion P k]
    refine (padic p l M).map_sum_le fun i _ => ?_
    rw [mul_comm]
    exact ((SigmaOriole.trivial (l:=l) p M).scale (⟨A i,w i⟩:M.L.toSubfield) _).trans
      ((mild (l:=l) p N).part_le b B i y)
  · intro h
    rw [local_expansion P k]
    exact (ringOf l φ).sum_mem fun i _ =>
      mul_mem ((stable (l:=l) N).part_mem b B i y h) (little_whole l M (w i))
  intro h
  have q := pool_pull E (y:=y) h
  refine ⟨∑ i,(weight b i y).val*A i,?_,?_⟩
  · exact M.L.sum_mem fun i _ =>
      mul_mem (M.mem_L.mpr (B.coeff N q.1 q.2 i)) (w i)
  rw [local_expansion P k,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [part_apply,factor b i q.1,IntermediateField.coe_mul,mul_assoc,mul_comm y.val]

#print axioms little_whole
#print axioms little_flat
#print axioms transfer
end
end SigmaMagpie

/-! Finite generation is needed only relative to the field of eigenvectors. -/

namespace SigmaMagpie
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}
open KaehlerDifferential SigmaOriole
variable {a : I → E} {b : Basis I E Ω[E⁄ℚ]}
open SigmaSparrow
variable {C F : IntermediateField ℚ K} {z r : I → K} {P : Derivation ℚ K K}

lemma dimension [Finite I] {B : Subfield K} {G : Set K}
    (s : S ⊆ G) (h : ∀ x : K, IsAlgebraic (adjoin ℚ S) x)
    (g : adjoin ℚ (S ∪ Set.range c)=⊤) :
    FiniteDimensional (Ground B G) K := by
  let E := Ground B G
  have i : adjoin ℚ S ≤ E.restrictScalars ℚ :=
    adjoin_le_iff.mpr fun _ p => subset_adjoin B G (s p)
  have m : adjoin E (Set.range c)=⊤ := by
    have a : adjoin ℚ (S ∪ Set.range c) ≤ (adjoin E (Set.range c)).restrictScalars ℚ := by
      apply adjoin_le_iff.mpr
      rintro x (hx|hx)
      · exact (adjoin E (Set.range c)).algebraMap_mem
          (⟨x,i (subset_adjoin _ _ hx)⟩ : E)
      exact subset_adjoin E _ hx
    rw [g] at a
    exact top_unique fun _ _ => a mem_top
  have : Algebra.EssFiniteType E K :=
    fg_top_iff.mp (m ▸ fg_adjoin_of_finite (F:=E) (Set.finite_range c))
  have alg : Algebra.IsAlgebraic E K := by
    constructor
    intro y
    exact IsAlgebraic.tower_top_of_subalgebra_le (show (adjoin ℚ S).toSubalgebra ≤
      (E.restrictScalars ℚ).toSubalgebra from i) (h y)
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic (F:=E) (E:=K)

lemma covering {u : I → E} (h : E=adjoin ℚ (S ∪ Set.range c))
    (w : ∀ i,(u i).val=c i) :
    adjoin ℚ (pull E S ∪ Set.range u)=⊤ := by
  have g : S ⊆ (E : Set K) := by rw [h];exact Set.subset_union_left.trans (subset_adjoin _ _)
  have e : E.val '' (pull E S ∪ Set.range u)=S ∪ Set.range c := by
    rw [Set.image_union,Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x,g hx⟩,rfl⟩),
      ←Set.range_comp,show E.val ∘ u = c from funext w]
  refine top_unique fun y _ => ?_
  have k : y.val ∈ (adjoin ℚ (pull E S ∪ Set.range u)).map E.val := by
    rw [adjoin_map,e,←h]
    exact y.property
  obtain ⟨z,hz,q⟩ := k
  exact E.val.injective q ▸ hz

#print axioms dimension
#print axioms covering
end
end SigmaMagpie

/-! Over a countably generated sparse model the diagonal operator suffices for algebraic coefficients. -/

namespace SigmaMagpie
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}
open KaehlerDifferential SigmaOriole
variable {a : I → E} {b : Basis I E Ω[E⁄ℚ]}
open SigmaSparrow
variable {C F : IntermediateField ℚ K} {z r : I → K} {P : Derivation ℚ K K}

set_option maxHeartbeats 700000 in
theorem horizontal [Finite I] (M : Model (rate V) φ)
    (f : S.Countable) (s : S ⊆ Pool (rate V) φ) (r : S ⊆ (ringOf l φ : Set K))
    (ht : t ∈ M.L) (tr : Transcendental ℚ t)
    (alg : ∀ x : K, IsAlgebraic (adjoin ℚ S) x) (gen : adjoin ℚ (S ∪ Set.range c)=⊤)
    (z : ∀ n,Z n ∈ Pool (rate V) φ) (g : Vanish (arch l M) Z)
    (h : Test (padic p l M) Z j c) : Test (arch l M) Z j c := by
  let _ := Fintype.ofFinite I
  have b : dSpan ℚ S=⊤ := dSpan_eq_top.mpr (top_unique fun x _ => mem_acl.mpr (alg x))
  obtain ⟨P,G,q,m,k,w,u⟩ := motion l M f s b ht tr
  have a (x : K) := transfer p l M q w (u x)
  let C := adjoin ℚ (neutral l M)
  have i := small_neutral l M
  have A := saturated (pool M) i (neutral_flat l M) m (fun x => (a x).1)
    (fun _ n e => subset_adjoin _ _ ⟨n,e⟩) (fun x => (a x).2.2.2) k
  have : FiniteDimensional (Ground C.toSubfield (saturate C (Pool (rate V) φ))) K :=
    dimension (s.trans (into C)) alg gen
  have o := SigmaSparrow.separates A (fun _ => SigmaSparrow.identity A _)
  refine SigmaPlume.compare o (little_flat l M) (SigmaOriole.trivial p M)
    (fun x => (a x).2.1) (fun n => (a _).2.2.2 (z n))
    (fun x hx => m x (i hx)) g ?_ h
  obtain ⟨d,_,nd,e⟩ := scale_many (c:=c) (fun j₀ =>
    scale_one (alg (c j₀)) (fun _ => adjoined M r) (fun _ => closed M r)) univ
  refine ⟨d,nd,fun j₀ => local_action A (fun _ => little_whole l M)
    (fun x => (a x).2.2.1) (fun _ => positive M) (e j₀ (mem_univ _))⟩

#print axioms horizontal
end
end SigmaMagpie

/-! Two-place comparison on a model generated by a countable sparse family and finite coefficients. -/

namespace SigmaMagpie
noncomputable section
open scoped NNReal Classical Topology
open Finset Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaSum
open SigmaLookup (rate rate_top Base)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
open SigmaChestnut (Width value)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLark SigmaPlume Module
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u} {S : Set K}
variable {x t : K} {v w : Valuation K ℝ≥0}
open OAI.NumberTheory.Transcendence.Fields IntermediateField
variable {I : Type} {j : ℕ → I} {c : I → K} {Z : ℕ → K}
variable {p : FinPlace ℚ} {E : IntermediateField ℚ K}
open KaehlerDifferential SigmaOriole
variable {a : I → E} {b : Basis I E Ω[E⁄ℚ]}
open SigmaSparrow
variable {C F : IntermediateField ℚ K} {z r : I → K} {P : Derivation ℚ K K}

set_option maxHeartbeats 650000 in
theorem lift_algebraic [Finite I] (M : Model (rate V) φ)
    (f : S.Countable) (hs : S ⊆ Pool (rate V) φ) (r : S ⊆ (ringOf l φ : Set K))
    (st : t ∈ S) (ht : t ∈ M.L) (tr : Transcendental ℚ t)
    (z : ∀ n, Z n ∈ adjoin ℚ S) (q : ∀ n,Z n ∈ Pool (rate V) φ)
    (g : Vanish (arch l M) Z) (a : ∀ i,IsAlgebraic (adjoin ℚ S) (c i))
    (h : Test (padic p l M) Z j c) : Test (arch l M) Z j c := by
  let E := adjoin ℚ (S ∪ Set.range c)
  have u : S ⊆ (E : Set K) := Set.subset_union_left.trans (subset_adjoin _ _)
  have w : adjoin ℚ S ≤ E := adjoin_le_iff.mpr u
  let b : I → E := fun i => ⟨c i,subset_adjoin _ _ (Or.inr ⟨i,rfl⟩)⟩
  let d : ℕ → E := fun n => ⟨Z n,w (z n)⟩
  let t' : E := ⟨t,u st⟩
  let ψ := φ.comp E.val.toRingHom
  have N : Model (rate V) ψ := ⟨M.lim,fun y => M.ht y.val⟩
  have e : pull E S ⊆ (ringOf l ψ : Set E) := fun _ hy => r hy
  have k : Transcendental ℚ t' := fun m => tr (m.algHom E.val)
  have l₁ : Test (padic p l N) d j b ↔ Test (padic p l M) Z j c :=
    restrict_test E.val.toRingHom (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have l₂ : Test (arch l N) d j b ↔ Test (arch l M) Z j c :=
    restrict_test E.val.toRingHom (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  apply l₂.mp
  exact SigmaMagpie.horizontal N (f.preimage E.val.injective)
    (fun _ hy => pool_pull E (hs hy)) e (t:=t') ht k (algebraic u (which S c a))
    (covering (S:=S) (c:=c) (u:=b) rfl (fun _ => rfl))
    (fun n => pool_pull E (q n)) g (l₁.mpr h)

open OAI.NumberTheory.Transcendence.FieldDerivation

theorem compare [Finite I] (M : Model (rate V) φ)
    (f : S.Countable) (hs : S ⊆ Pool (rate V) φ) (r : S ⊆ (ringOf l φ : Set K))
    (st : t ∈ S) (ht : t ∈ M.L) (tr : Transcendental ℚ t)
    (z : ∀ n, Z n ∈ adjoin ℚ S) (q : ∀ n,Z n ∈ Pool (rate V) φ)
    (g : Vanish (arch l M) Z)
    (gen : adjoin ℚ (S ∪ Set.range c)=⊤)
    (h : Test (padic p l M) Z j c) : Test (arch l M) Z j c := by
  let _ := Fintype.ofFinite I
  let E := adjoin ℚ S
  refine descend (fun x => IsAlgebraic E x) ?_
    (fun b => lift_algebraic M f hs r st ht tr z q g) univ (fun i _ => mem_univ i) h
  intro x hx
  obtain ⟨P,a⟩ := not_forall.mp fun u => hx (isAlgebraic_iff_deriv_zero.mpr u)
  let s := (Set.finite_range c).toFinset
  have u (y : K) : IsAlgebraic (adjoin ℚ (S ∪ ↑s)) y := by
    rw [←mem_acl,show (s : Set K)=Set.range c from Set.Finite.coe_toFinset _,gen]
    exact (⊤:IntermediateField ℚ K).le_acl mem_top
  exact ⟨P.restrictScalars ℚ,a,fun i => P.map_algebraMap ⟨Z i,z i⟩,
    vertical p l M s u hs _ (fun y hy => P.map_algebraMap ⟨y,subset_adjoin _ _ hy⟩)⟩

#print axioms lift_algebraic
#print axioms compare
end
end SigmaMagpie

/-! Uniform two-place comparison for countably many sparse generators. -/

namespace SigmaMagpie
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
open SigmaNightjar

set_option maxHeartbeats 550000 in
lemma attach [Finite I] (l : Tendsto V u atTop)
    (f : S.Countable) (s : ∀ x ∈ S, Block l x) (r : t ∈ S)
    (ht : t ∈ Base l) (tr : Transcendental ℚ t)
    (q : ∀ n,Z n ∈ adjoin ℚ S) (z : ∀ n,Z n ≠ 0 ∧ Sparse u (rate V) (Z n))
    (a : ∀ i,c i ∈ small (rate_top l)) (g : Falls (value V) Z)
    (h : Falls (SigmaOriole.norm p V) (sums (fun i => Z i*c (j i)))) :
    Falls (value V) (sums (fun i => Z i*c (j i))) := by
  let K := adjoin ℚ (S ∪ Set.range c)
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
  have ff : (SigmaOriole.pull K S).Countable := f.preimage K.val.injective
  refine SigmaMagpie.compare M ff ?_ ?_ (t:=t') r ht (fun h => tr (h.algHom K.val))
    (fun n => belongs k (q n)) ?_ g
    (covering (S:=S) (c:=c) (u:=b) rfl (fun _ => rfl)) (l₁.mpr h)
  · intro y hy
    have w := s y.val hy
    exact ⟨fun e => w.2.1 (congrArg Subtype.val e),w.2.2.1⟩
  · exact fun y hy => (s y.val hy).2.2.2
  · exact fun n => ⟨fun e => (z n).1 (congrArg Subtype.val e),(z n).2⟩

theorem countable [Finite I] (l : Tendsto V u atTop)
    (f : S.Countable) (s : ∀ x ∈ S, Block l x)
    (q : ∀ n,Z n ∈ adjoin ℚ S) (z : ∀ n,Z n ≠ 0 ∧ Sparse u (rate V) (Z n))
    (a : ∀ i,c i ∈ small (rate_top l)) (g : Falls (value V) Z)
    (h : Falls (SigmaOriole.norm p V) (sums (fun i => Z i*c (j i)))) :
    Falls (value V) (sums (fun i => Z i*c (j i))) := by
  obtain ⟨t,m,w⟩ := parameter l
  have e : t ≠ 0 := fun u => w (u.symm ▸ isAlgebraic_zero)
  refine attach l (f.insert t) ?_ (Set.mem_insert _ _) m w
    (fun n => adjoin.mono ℚ _ _ (Set.subset_insert _ _) (q n)) z a g h
  rintro x (rfl|b)
  · exact ⟨little_le _ m,e,sparse_of_little _ m e,
      (SigmaOriole.whole_iff (l:=l)).mpr (whole_little _ m)⟩
  exact s _ b

#print axioms attach
#print axioms countable
end
end SigmaMagpie

/-! Taking a rational denominator never enlarges its prime support. -/

namespace SigmaMagpie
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
open SigmaNightjar
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open ArithmeticJacobian

lemma den_unit {q : ℚ} (n : q ≠ 0) (h : p.abv q=1) :
    p.abv (q.den:ℚ)=1 := by
  by_contra g
  have k := SigmaRank.ord_strict (P:=p) (z:=(q.den:ℤ))
    (by exact_mod_cast q.den_nz) (by rwa [Int.cast_natCast])
  have a := SigmaRank.unit_of (x:=q.den) (z:=q.num) k
    (Rat.num_ne_zero.mpr n)
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced.symm))
  rw [←Rat.den_mul_eq_num,map_mul,h,mul_one] at a
  exact g a

lemma den_cost {q : ℚ} (n : q ≠ 0) : cost (q.den:ℚ) ≤ cost q := by
  apply (fee_mean (by exact_mod_cast q.den_nz)).le (fee_mean n)
  intro v
  by_cases d : v.abv (q.den:ℚ)=1
  · rw [fee_zero d];exact fee_nn ..
  rw [fee_eq d]
  cases v with
  | inf a => exact (show (0:ℝ) ≤ _ from fee_nn ..)
  | fin a =>
    have k : (Place.fin a).abv q ≠ 1 := fun h => d (den_unit (p:=a) n h)
    exact (fee_eq k).symm.le

def denom (x : U u) := N u (fun i => (x.rep i).den)

lemma clear (l : Tendsto V u atTop) (x : U u) : denom x*x ∈ regular l := by
  have a : denom x*x=liftQ u (fun i => ((x.rep i).num:ℚ)) := by
    have f : denom x*liftQ u x.rep=liftQ u (fun i => ((x.rep i).num:ℚ)) := by
      rw [denom,N,←map_mul]
      exact congrArg (liftQ u) (funext fun i => Rat.den_mul_eq_num _)
    simpa only [liftQ,mk_rep] using f
  rw [a]
  exact SigmaDenominators.int_mem l (fun i => (x.rep i).num)

#print axioms den_unit
#print axioms den_cost
#print axioms clear
end
end SigmaMagpie

/-! Real vanishing follows from vanishing at a finite place with no restriction on how sparse weights vary. -/

namespace SigmaMagpie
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
open SigmaNightjar

def Light (l : Tendsto V u atTop) (x : U u) :=
  x ∈ small (rate_top l) ∧ x ≠ 0 ∧ Sparse u (rate V) x

lemma pair (h : Light l x) : Block l (denom x) ∧ Block l (denom x*x) := by
  have d : denom x ≠ 0 := int_ne (.of_forall fun i => (x.rep i).den_pos)
  have b : denom x ∈ small (rate_top l) := by
    obtain ⟨C,g⟩ := mem_bddHeight.mp h.1
    refine mk_mem_bddHeight.mpr ⟨C,?_⟩
    filter_upwards [g] with i t
    rw [log_nat (x.rep i).den_nz]
    exact (SigmaDenominators.cost_le _).trans t
  have s : Sparse u (rate V) (denom x) :=
    sparse_mk.mpr ((Tiny.mono h.2.2) ((ne_rep h.2.1).mono fun _ w => den_cost w))
  exact ⟨⟨b,d,s,SigmaDenominators.nat_mem l _⟩,
    mul_mem b h.1,mul_ne_zero d h.2.1,times d h.2.1 s h.2.2,clear l x⟩

theorem arbitrary [Finite I] (l : Tendsto V u atTop)
    (z : ∀ n,Light l (Z n)) (a : ∀ i,c i ∈ small (rate_top l))
    (g : Falls (value V) Z)
    (h : Falls (SigmaOriole.norm p V) (sums (fun i => Z i*c (j i)))) :
    Falls (value V) (sums (fun i => Z i*c (j i))) := by
  let S := Set.range (fun n => denom (Z n)) ∪ Set.range (fun n => denom (Z n)*Z n)
  have f : S.Countable := (Set.countable_range _).union (Set.countable_range _)
  refine countable l f ?_ ?_ (fun n => (z n).2) a g h
  · rintro _ (⟨n,rfl⟩|⟨n,rfl⟩)
    · exact (pair (z n)).1
    exact (pair (z n)).2
  intro n
  have w : denom (Z n) ∈ adjoin ℚ S := subset_adjoin _ _ (Or.inl ⟨n,rfl⟩)
  have e : denom (Z n)*Z n ∈ adjoin ℚ S := subset_adjoin _ _ (Or.inr ⟨n,rfl⟩)
  simpa only [inv_mul_cancel_left₀ (pair (z n)).1.2.1] using mul_mem (inv_mem w) e

#print axioms pair
#print axioms arbitrary
end
end SigmaMagpie
