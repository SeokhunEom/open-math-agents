import SigmaPinRank
import SigmaRankAll
import SigmaChordPaper

/-! One equation for all choices of five signed differences in a common window. -/

/-! In a rational ultrapower every element algebraic over the rationals is rational. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}

open Polynomial

lemma constant (u : Ultrafilter ℕ) (a : ℚ) :
    liftQ u (fun _ => a)=algebraMap ℚ (U u) a := by
  exact (liftQ u).toRatAlgHom.commutes a

lemma rational (h : IsAlgebraic ℚ x) : ∃ p : ℚ,algebraMap ℚ (U u) p=x := by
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
  exact ⟨p,(constant u p).symm.trans (mk_eq_iff.mpr g)⟩

#print axioms constant
#print axioms rational
end
end SigmaKey

/-! Linear independence over the rationals survives when an algebraic generating tuple stays independent. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}

lemma goes [Fintype J] {F : IntermediateField ℚ (U u)}
    (a : AlgebraicIndependent F z)
    (h : ∀ i,y i∈(adjoin ℚ (Set.range z)).acl)
    (v : LinearIndependent ℚ y) :
    LinearIndependent F y := by
  have g := IntermediateField.AlgebraicDisjoint.of_ai a le_rfl
  apply g.li_of_li_alg _ h
  rw [Fintype.linearIndependent_iff]
  intro b e i
  choose p hp using fun t => rational (mem_algebraicClosure_iff.mp (b t).property.2)
  have k : ∑ t,p t • y t=0 := by
    refine Eq.trans (sum_congr rfl fun t _ => ?_) e
    rw [Algebra.smul_def,hp]
    rfl
  apply Subtype.ext
  rw [←hp,Fintype.linearIndependent_iff.mp v _ k i,map_zero]
  rfl

lemma extension (l : Tendsto N u atTop) (w : x∈(adjoin ℚ T).acl) : x∈SigmaTri.field l T := by
  apply mem_acl.mpr
  apply (SigmaBracketBound.base_iff (K:=constantField l) (A:=T)).mpr
  apply mem_acl.mp
  exact acl_mono (adjoin.mono ℚ _ _ Set.subset_union_right) w

#print axioms goes
#print axioms extension
end
end SigmaKey

/-! Compare the two realizations of rational sequences under finite linear combinations. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}
open SigmaChord (Tag Chain Returns view raw data)
variable {d m : ℕ}

def column (u : Ultrafilter ℕ) (τ a q : ℕ → ℕ) (t : Tag) : U u :=
  variableAt u (raw τ a q t)

lemma independent [Fintype J] (p : J → Tag)
    (v : LinearIndependent ℚ (data u τ a q ∘ p)) :
    LinearIndependent ℚ (column u τ a q ∘ p) := by
  rw [Fintype.linearIndependent_iff] at v ⊢
  intro g w
  apply v g
  let R := fun t i => (raw τ a q (p t) i:ℚ)
  have h : liftQ u (∑ t,g t • R t)=0 := by
    change (liftQ u).toRatAlgHom (∑ t,g t • R t)=0
    rw [map_sum]
    simp only [map_smul]
    exact w
  have z : ((↑(∑ t,g t • R t : ℕ → ℚ) : SigmaTone.U u))=0 := by
    rw [←Germ.coe_zero]
    exact Germ.coe_eq.mpr (mk_eq_zero.mp h)
  rw [Germ.coe_sum] at z
  simp only [Germ.coe_smul] at z
  exact z

lemma natural (c : Chain u N τ a q 5) (t : Tag) :
    SigmaBox.Natural u N (column u τ a q t) := by
  refine ⟨raw τ a q t,?_,rfl⟩
  cases t with
  | one => exact (c.tend.eventually (eventually_ge_atTop 1)).mono fun _ w => one_le_pow₀ w
  | left i => exact (c.left i).mono fun _ w => w.2.2
  | right i => exact (c.right i).mono fun _ w => w.2.2

#print axioms independent
#print axioms natural
end
end SigmaKey

/-! A rational transcendence basis drawn from the observations cannot stay independent over the table constants. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}
open SigmaChord (Tag Chain Returns view raw data)
variable {d m : ℕ}

local notation "values" => column u τ a q

theorem drop [Finite I] (c : Chain u N τ a q 5) (e : Returns u τ) (s : I → Tag)
    (h : ∀ t,values t∈(adjoin ℚ (Set.range (values ∘ s))).acl) :
    ¬AlgebraicIndependent (constants c.tend) (values ∘ s) := by
  intro f
  let l := c.tend
  let T := Set.range (values ∘ s)
  have fin : T.Finite := Set.finite_range _
  have b : ∀ x∈T,SigmaBox.Natural u N x := by
    rintro _ ⟨i,rfl⟩
    exact natural c _
  obtain ⟨k,r⟩ := SigmaPin.robust l fin b
  let F := constants l
  let W := Submodule.span F (SigmaBox.locus l T)
  have : FiniteDimensional F W := SigmaBox.finite_locus l fin b (SigmaPin.preserve r)
  obtain ⟨J,p,_,w,j⟩ := exists_linearIndependent' ℚ (data u τ a q)
  have v : LinearIndependent ℚ (values ∘ p) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    exact fun t => independent (p ∘ (Subtype.val : t → J)) (j.comp _ Subtype.val_injective)
  have g : LinearIndependent F (values ∘ p) := by
    rw [linearIndependent_iff_finset_linearIndependent] at v ⊢
    exact fun t => goes (F:=constantField l) f (fun i => h _) (v t)
  let Z : J → W := fun i => ⟨_,Submodule.subset_span
    (show values (p i)∈SigmaBox.locus l T from ⟨extension l (h _),natural c _⟩)⟩
  have r₀ : LinearIndependent F Z := LinearIndependent.of_comp W.subtype g
  have j₀ : Finite J := r₀.finite
  apply c.infinite e
  rw [SigmaChord.span,←w]
  exact Module.Finite.span_of_finite ℚ (Set.finite_range _)

#print axioms drop
end
end SigmaKey

/-! Read every fixed prefix of the sampled prime chain both as naturals and as field elements. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}
open SigmaChord (Tag Chain Returns view raw data)
variable {d m : ℕ}
def Run (u : Ultrafilter ℕ) (N τ a q : ℕ → ℕ) :=
  ∀ k : ℕ,∀ᶠ i in u, SigmaSieve.Chain (N i) k (view τ a i) (view τ q i)

lemma Run.chain (r : Run u N τ a q) (l : Tendsto N u atTop) : Chain u N τ a q 5 := by
  refine ⟨l,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · filter_upwards [r i] with n h
    obtain ⟨s,t,_,_,_,b,_,g⟩ := h.1 i le_rfl
    exact ⟨s,b,(Nat.le_mul_of_pos_right _ (pow_pos t.pos _)).trans g⟩
  · filter_upwards [r i] with n h
    obtain ⟨s,t,_,_,_,_,b,g⟩ := h.1 i le_rfl
    exact ⟨t,b,(Nat.le_self_pow (by decide : 2≠0) _).trans
      ((Nat.le_mul_of_pos_left _ s.pos).trans g)⟩
  · exact (r (i+1)).mono fun _ h => h.2 i (Nat.lt_succ_self i)
  · exact (r i).mono fun _ h => (h.1 i le_rfl).2.2.2.2.1

open MvPolynomial in
lemma vanish {H : Type} {f : ℕ → H → ℕ}
    {P : MvPolynomial H ℚ} (p : P≠0)
    (w : ∀ᶠ n in u,eval (fun i => (f n i:ℚ)) P=0) :
    ¬AlgebraicIndependent ℚ (fun i => variableAt u (fun n => f n i)) := by
  intro j
  let v := fun i n => (f n i:ℚ)
  have t : aeval v P = fun n => eval (fun i => (f n i:ℚ)) P := by
    funext n
    let g := Pi.evalRingHom (fun _ : ℕ => ℚ) n
    rw [←aeval_eq_eval]
    exact DFunLike.congr_fun (comp_aeval v g.toRatAlgHom) P
  apply p
  apply (algebraicIndependent_iff.mp j) P
  exact (DFunLike.congr_fun (comp_aeval v (liftQ u).toRatAlgHom) P).symm.trans
    (by change liftQ u (aeval v P)=0;rw [t];exact mk_eq_zero.mpr w)

#print axioms Run.chain
#print axioms vanish
end
end SigmaKey

/-! Six prime observations in any fixed prefix are algebraically dependent over the rationals. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}
open SigmaChord (Tag Chain Returns view raw data)
variable {d m : ℕ}
local notation "obs" => column u τ a q

lemma at_one : obs Tag.one=1 := by
  unfold column variableAt
  simp only [raw,Nat.cast_one]
  exact map_one (liftQ u)

lemma available (τ a q : ℕ → ℕ) (i : ℕ) {t : Tag} (h : t≠Tag.one)
    (w : SigmaChord.index t≤ m) :
    SigmaRank.Available m (view τ q i) (view τ a i) (raw τ a q t i) := by
  cases t with
  | one => exact (h rfl).elim
  | left j => exact .inr ⟨j,w,.inr (.inl rfl)⟩
  | right j => exact .inr ⟨j,w,.inl rfl⟩

theorem six (r : Run u N τ a q) (l : Tendsto N u atTop) (s : Fin 6 → Tag) :
    ¬AlgebraicIndependent ℚ (obs ∘ s) := by
  intro h
  have good (i) : s i≠Tag.one := by
    intro g
    have t := h.transcendental i
    rw [Function.comp_apply,g,at_one] at t
    exact t isAlgebraic_one
  let m := univ.sup fun i => SigmaChord.index (s i)
  have w (i) : SigmaChord.index (s i)≤ m :=
    le_sup (f:=fun j => SigmaChord.index (s j)) (mem_univ i)
  obtain ⟨P,p,e⟩ := SigmaRank.polynomial m
  refine vanish (u:=u) (f:=fun n i => raw τ a q (s i) n) p ?_ h
  filter_upwards [l.eventually (eventually_ge_atTop 256),r (m+1)] with i a₀ u₀
  simpa only [Nat.cast_zero,sub_zero] using e a₀ u₀.1 u₀.2
    (fun j => raw τ a q (s j) i) (fun _ => 0)
    (fun j => available τ a q i (good j) (w j)) (fun _ => .inl rfl)

#print axioms at_one
#print axioms available
#print axioms six
end
end SigmaKey

/-! Any five observations on a recurrent path are algebraically dependent over the table constants. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}
open SigmaChord (Tag Chain Returns view raw data)
variable {d m : ℕ}
local notation "obs" => column u τ a q

lemma basis (r : Run u N τ a q) (l : Tendsto N u atTop) (s : Fin 5 → Tag)
    (h : AlgebraicIndependent ℚ (obs ∘ s)) (t : Tag) :
    obs t∈(adjoin ℚ (Set.range (obs ∘ s))).acl := by
  by_contra w
  have p : Transcendental (adjoin ℚ (Set.range (obs ∘ s))) (obs t) :=
    fun e => w (mem_acl.mpr e)
  let f : Fin 5 ⊕ Unit → Tag := Sum.elim s (fun _ => t)
  have j : AlgebraicIndependent ℚ (obs ∘ f) := by
    rw [show obs ∘ f=Sum.elim (obs ∘ s) (fun _ => obs t) by funext i;cases i <;> rfl]
    exact ai_sum_iff.mpr ⟨h,algebraicIndependent_unique_type_iff.mpr p⟩
  let e : Fin 6 ≃ (Fin 5 ⊕ Unit) := (Fintype.equivFinOfCardEq (by simp)).symm
  exact six r l (f ∘ e) (j.comp _ e.injective)

theorem five (r : Run u N τ a q) (l : Tendsto N u atTop) (e : Returns u τ)
    (s : Fin 5 → Tag) : ¬AlgebraicIndependent (constants l) (obs ∘ s) := by
  intro t
  have f : AlgebraicIndependent (constantField l) (obs ∘ s) := t
  have g := f.restrictScalars (algebraMap ℚ (constantField l)).injective
  exact drop (r.chain l) e s (basis r l s g) t

#print axioms basis
#print axioms five
end
end SigmaKey

/-! A set with no independent five-tuple has at most four generating coordinates up to algebraic closure. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}
open SigmaChord (Tag Chain Returns view raw data)
variable {d m : ℕ}
local notation "obs" => column u τ a q
open KaehlerDifferential OAI.NumberTheory.Transcendence.Fields

lemma reduce {K : Type} [Field K] [Algebra K (U u)] (x : I → U u)
    (h : ∀ s : Fin 5 → I,¬AlgebraicIndependent K (x ∘ s)) :
    ∃ (J : Type) (_ : Fintype J) (p : J → I),Fintype.card J≤4 ∧
      dSpan K (Set.range (x ∘ p))=dSpan K (Set.range x) := by
  let w := D K (U u) ∘ x
  obtain ⟨J,p,_,e,b⟩ := exists_linearIndependent' (U u) w
  have f : ∀ t : Fin 5 → J,¬Function.Injective t := by
    intro t j
    apply h (p ∘ t)
    exact ai_iff_li_differential.mpr (b.comp _ j)
  have k : Finite J := by
    by_contra! g
    exact f _ ((Infinite.natEmbedding J).injective.comp (Fin.val_injective (n:=5)))
  let _ := Fintype.ofFinite J
  refine ⟨J,inferInstance,p,?_,?_⟩
  · by_contra! g
    obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 5) ≤ Fintype.card J by rw [Fintype.card_fin]; omega)
    exact f t t.injective
  simp only [dSpan,←Set.range_comp]
  exact e

lemma dependent {K : Type} [Field K] [Algebra K (U u)] (x : I → U u)
    (h : ∀ s : Fin 5 → I,¬AlgebraicIndependent K (x ∘ s))
    (z : Fin 5 → U u) (g : ∀ i,z i∈(adjoin K (Set.range x)).acl) :
    ¬AlgebraicIndependent K z := by
  obtain ⟨J,_,p,a,b⟩ := reduce x h
  intro t
  let V := Submodule.span (U u) (Set.range (D K (U u) ∘ (x ∘ p)))
  have ve : V=dSpan K (Set.range x) := by
    rw [←b,dSpan,←Set.range_comp]
  have d (i) : D K (U u) (z i)∈V := by
    rw [ve,mem_dSpan]
    exact g i
  let f : Fin 5 → V := fun i => ⟨_,d i⟩
  have r : LinearIndependent (U u) f :=
    LinearIndependent.of_comp V.subtype (ai_iff_li_differential.mp t)
  have c : finrank (U u) V≤4 := by
    exact (finrank_range_le_card (R:=U u) (D K (U u) ∘ (x ∘ p))).trans a
  have : FiniteDimensional (U u) V := by
    exact Module.Finite.span_of_finite (U u) (Set.finite_range (D K (U u) ∘ (x ∘ p)))
  have z₀ := r.fintype_card_le_finrank
  rw [Fintype.card_fin] at z₀
  omega

#print axioms reduce
#print axioms dependent
end
end SigmaKey

/-! Realize one polynomial over the short-table field by rational polynomials of uniformly bounded degree. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}
open SigmaChord (Tag Chain Returns view raw data)
variable {d m : ℕ}
local notation "obs" => column u τ a q
open MvPolynomial
open SigmaTables (plain)
variable {P : MvPolynomial (Fin 5) (constants l)}

abbrev Poly := MvPolynomial (Fin 5) ℚ

def specialize (P : MvPolynomial (Fin 5) (constants l)) (i : ℕ) : Poly :=
  ∑ t∈P.support,monomial t ((P.coeff t).val.rep i)

lemma short (P : MvPolynomial (Fin 5) (constants l)) :
    SigmaLookup.Small u N plain (specialize P) := by
  let f (i : ℕ) (t : P.support) := (P.coeff t.val).val.rep i
  have g : SigmaLookup.Small u N plain f := by
    apply SigmaLookup.tuple
    exact fun t => SigmaLookup.mem_lookup.mp (SigmaTables.mem_constants.mp (P.coeff t.val).property).2
  let b (x : P.support → ℚ) : Poly := ∑ t∈P.support.attach,monomial t.val (x t)
  have e : specialize P=(fun i => b (f i)) := by
    funext i
    exact (sum_attach P.support (fun t => monomial t ((P.coeff t).val.rep i))).symm
  rw [e]
  exact g.map b

lemma degree_bound (h : P≠0) :
    ∃ D : ℕ,∀ᶠ i in u,specialize P i≠0 ∧ (specialize P i).totalDegree≤ D := by
  obtain ⟨t,w⟩ := support_nonempty.mpr h
  have e : liftQ u (P.coeff t).val.rep≠0 := by
    rw [mk_rep]
    exact fun p => MvPolynomial.mem_support_iff.mp w (Subtype.ext p)
  refine ⟨P.support.sup (fun t => t.sum (fun _ => id)),?_⟩
  filter_upwards [mk_ne_zero.mp e] with i z
  constructor
  · have a : (specialize P i).coeff t=(P.coeff t).val.rep i := by
      simp [specialize,coeff_sum,coeff_monomial,w]
    intro b
    rw [b] at a
    exact z a.symm
  · exact totalDegree_finsetSum_le fun j p => (totalDegree_monomial_le _ _).trans (le_sup (f:=fun t => t.sum (fun _ => id)) p)

#print axioms short
#print axioms degree_bound
end
end SigmaKey

/-! Evaluate a polynomial in the ultrafield by specializing all its coefficients simultaneously. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}
open SigmaChord (Tag Chain Returns view raw data)
variable {d m : ℕ}
local notation "obs" => column u τ a q
open MvPolynomial
open SigmaTables (plain)
variable {P : MvPolynomial (Fin 5) (constants l)}

lemma evaluate (P : MvPolynomial (Fin 5) (constants l)) (v : ℕ → Fin 5 → ℚ) :
    liftQ u (fun i => eval (v i) (specialize P i))=aeval (fun j => liftQ u (fun i => v i j)) P := by
  let f (j : Fin 5) (i : ℕ) := v i j
  let C (t : Fin 5 →₀ ℕ) := (P.coeff t).val.rep
  have b : (fun i => eval (v i) (specialize P i)) =
      ∑ t∈P.support,C t*t.prod (fun j m => f j ^ m) := by
    funext i
    simp only [specialize,map_sum,eval_monomial,C,Finset.sum_apply,Pi.mul_apply,
      Finsupp.prod,f,Finset.prod_apply,Pi.pow_apply]
  rw [b,map_sum]
  conv_rhs => rw [P.as_sum,map_sum]
  apply sum_congr rfl
  intro t _
  rw [map_mul,aeval_monomial]
  simp only [C,mk_rep,Finsupp.prod,map_prod,map_pow,f]
  rfl

def Hit (v : J → ℚ) (p : Poly) := ∀ s : Fin 5 → J,eval (v ∘ s) p=0

lemma common [Fintype J] (v : ℕ → J → ℚ)
    (h : ∀ s : Fin 5 → J,¬AlgebraicIndependent (constants l)
      (fun j => liftQ u (fun i => v i (s j)))) :
    ∃ (F : ℕ → Poly) (D : ℕ),SigmaLookup.Small u N plain F ∧
      ∀ᶠ i in u,F i≠0 ∧ (F i).totalDegree≤ D ∧ Hit (v i) (F i) := by
  let y (s : Fin 5 → J) (j : Fin 5) := liftQ u (fun i => v i (s j))
  have b (s : Fin 5 → J) : ∃ P : MvPolynomial (Fin 5) (constants l),P≠0 ∧ aeval (y s) P=0 := by
    have r := h s
    rw [algebraicIndependent_iff] at r
    push Not at r
    obtain ⟨P,p,q⟩ := r
    exact ⟨P,q,p⟩
  choose P p q using b
  let A := ∏ s,P s
  obtain ⟨D,d⟩ := degree_bound (show A≠0 from prod_ne_zero_iff.mpr (fun s _ => p s))
  have w (s : Fin 5 → J) : ∀ᶠ i in u,eval (v i ∘ s) (specialize A i)=0 := by
    apply mk_eq_zero.mp
    change liftQ u (fun i => eval (v i ∘ s) (specialize A i))=0
    rw [evaluate]
    change aeval (y s) (∏ t,P t)=0
    rw [map_prod]
    exact prod_eq_zero (mem_univ s) (q s)
  refine ⟨_,D,short A,?_⟩
  filter_upwards [d,eventually_all.mpr w] with i g e
  exact ⟨g.1,g.2,e⟩

#print axioms evaluate
#print axioms common
end
end SigmaKey

/-! Degree-bounded lists with a fixed power bound can be combined finitely many times. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}
open SigmaChord (Tag Chain Returns view raw data)
variable {d m : ℕ}
local notation "obs" => column u τ a q
open MvPolynomial
open SigmaTables (plain)
variable {P : MvPolynomial (Fin 5) (constants l)}
open SigmaChord (shift advance sample level pos read_sample)
variable {k L M i j : ℕ} {V W : ℕ → Finset Poly}

def Proper (D : ℕ) (S : Finset Poly) := ∀ p∈S,p≠0 ∧ p.totalDegree≤ D

def Budget (k : ℕ) (V : ℕ → Finset Poly) :=
  ∃ C D : ℕ,∀ᶠ n in atTop,(V n).card^(k+1)≤ C*n ∧ Proper D (V n)

lemma free (k : ℕ) : Budget k (fun _ => ∅) := by
  exact ⟨0,0,by simp [Proper]⟩

lemma Budget.union (a : Budget k V) (b : Budget k W) :
    Budget k (fun n => V n ∪ W n) := by
  obtain ⟨C,D,v⟩ := a
  obtain ⟨B,E,w⟩ := b
  refine ⟨2^(k+1)*max C B,max D E,?_⟩
  filter_upwards [v,w] with n x y
  constructor
  · have p : (V n∪W n).card ≤ 2 * max (V n).card (W n).card :=
      (card_union_le _ _).trans (by omega)
    apply (Nat.pow_le_pow_left p (k+1)).trans
    rw [mul_pow,mul_assoc]
    apply Nat.mul_le_mul_left
    rcases le_total (V n).card (W n).card with e|e
    · rw [max_eq_right e]
      exact y.1.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
    rw [max_eq_left e]
    exact x.1.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  intro p h
  rcases mem_union.mp h with e|e
  · exact ⟨(x.2 p e).1,(x.2 p e).2.trans (le_max_left _ _)⟩
  exact ⟨(y.2 p e).1,(y.2 p e).2.trans (le_max_right _ _)⟩

lemma Budget.bound (v : Budget k V) : ∃ D : ℕ,∀ᶠ n in atTop,
    (V n).card^k≤ n ∧ Proper D (V n) := by
  obtain ⟨C,D,b⟩ := v
  refine ⟨D,?_⟩
  filter_upwards [b,eventually_ge_atTop (C^k)] with n h e
  refine ⟨?_,h.2⟩
  rcases le_or_gt (V n).card C with w|w
  · exact (Nat.pow_le_pow_left w k).trans e
  apply Nat.le_of_mul_le_mul_right _ (Nat.zero_le C |>.trans_lt w)
  rw [←pow_succ,mul_comm n]
  exact h.1.trans (Nat.mul_le_mul_right _ w.le)

#print axioms free
#print axioms Budget.union
#print axioms Budget.bound
end
end SigmaKey

/-! Every finite family of algebraic observables admits one common equation read from a short list. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}
open SigmaChord (Tag Chain Returns view raw data)
variable {d m : ℕ}
local notation "obs" => column u τ a q
open MvPolynomial
open SigmaTables (plain)
variable {P : MvPolynomial (Fin 5) (constants l)}
open SigmaChord (shift advance sample level pos read_sample)
variable {k L M i j : ℕ} {V W : ℕ → Finset Poly}
variable {G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ}

def Observable (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) :=
  ∀ {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} (l : Tendsto N u atTop), Run u N τ a q →
    ∀ j,liftQ u (fun i => G (view τ a i) (view τ q i) j)∈
      (adjoin (constants l) (Set.range (column u τ a q))).acl

lemma point [Fintype J] (g : Observable G) (r : Run u N τ a q)
    (l : Tendsto N u atTop) (e : Returns u τ) (k : ℕ) :
    ∃ V,Budget k V ∧ ∀ᶠ i in u,∃ p∈V (N i),Hit (G (view τ a i) (view τ q i)) p := by
  let v := fun i => G (view τ a i) (view τ q i)
  have f (s : Fin 5 → J) : ¬AlgebraicIndependent (constants l)
      (fun j => liftQ u (fun i => v i (s j))) :=
    dependent obs (five r l e) _ (fun j => g l r (s j))
  obtain ⟨F,D,b,h⟩ := common v f
  obtain ⟨B,t,w⟩ := b (k+1)
  let V (n : ℕ) := (B n ()).filter (fun p => p≠0 ∧ p.totalDegree≤ D)
  refine ⟨V,⟨1,D,?_⟩,?_⟩
  · filter_upwards [t] with n s
    rw [one_mul]
    exact ⟨(Nat.pow_le_pow_left (card_filter_le _ _) _).trans (s ()),
      fun _ p => (mem_filter.mp p).2⟩
  filter_upwards [w,h] with i wi hi
  exact ⟨F i,mem_filter.mpr ⟨wi,hi.1,hi.2.1⟩,hi.2.2⟩

#print axioms point
end
end SigmaKey

/-! Countably many trajectories suffice to witness all possible failures of finite covers. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}
open SigmaChord (Tag Chain Returns view raw data)
variable {d m : ℕ}
local notation "obs" => column u τ a q
open MvPolynomial
open SigmaTables (plain)
variable {P : MvPolynomial (Fin 5) (constants l)}
open SigmaChord (shift advance sample level pos read_sample)
variable {k L M i j : ℕ} {V W : ℕ → Finset Poly}
variable {G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ}

def Miss (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) (m n L : ℕ) (S : Finset Poly)
    (a q : ℕ → ℕ) :=
  SigmaSieve.Chain n L a q ∧ ∀ i,i+m≤ L → ∀ p∈S,¬Hit (G (shift a i) (shift q i)) p

def Represents (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) (m : ℕ)
    (N B : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) :=
  ∀ (n L : ℕ) (S : Finset Poly),(∃ a q,Miss G m n L S a q) →
    ∃ r,N r=n ∧ B r=L ∧ Miss G m n L S (A r) (Q r)

lemma select (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) (m : ℕ) :
    ∃ N B A Q,Represents G m N B A Q := by
  obtain ⟨f,h⟩ := exists_surjective_nat (ℕ × ℕ × Finset Poly)
  have w (n L : ℕ) (S : Finset Poly) (p : ∃ a q,Miss G m n L S a q) :
      ∃ a q,Miss G m n L S a q := p
  choose! a q e using w
  refine ⟨fun r => (f r).1,fun r => (f r).2.1,fun r => a (f r).1 (f r).2.1 (f r).2.2,
    fun r => q (f r).1 (f r).2.1 (f r).2.2,?_⟩
  intro n L S p
  obtain ⟨r,g⟩ := h (n,L,S)
  exact ⟨r,by simpa [g] using e n L S p⟩

def Covers (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) (k m : ℕ) :=
  ∃ L D : ℕ,m< L ∧ ∀ᶠ n in atTop,∃ S : Finset Poly,S.card^k≤ n ∧ Proper D S ∧
    ∀ a q,SigmaSieve.Chain n L a q →
      ∃ i,i+m≤ L ∧ ∃ p∈S,Hit (G (shift a i) (shift q i)) p

lemma escape (f : ¬Covers G k m) (v : Budget k V) (D : ℕ) :
    ∃ n L,D≤ n ∧ D+m≤ L ∧ ∃ a q,Miss G m n L (V n) a q := by
  obtain ⟨d,h⟩ := v.bound
  by_contra! b
  refine f ⟨D+m+1,d,by omega,?_⟩
  filter_upwards [h,eventually_ge_atTop D] with n g y
  refine ⟨V n,g.1,g.2,?_⟩
  intro a q c
  by_contra! z
  exact b n _ y (Nat.le_succ _) a q ⟨c,z⟩

#print axioms select
#print axioms escape
end
end SigmaKey

/-! Moving the observation point by one step preserves avoidance on a sufficiently long counterexample. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}
open SigmaChord (Tag Chain Returns view raw data)
variable {d m : ℕ}
local notation "obs" => column u τ a q
open MvPolynomial
open SigmaTables (plain)
variable {P : MvPolynomial (Fin 5) (constants l)}
open SigmaChord (shift advance sample level pos read_sample)
variable {k L M i j : ℕ} {V W : ℕ → Finset Poly}
variable {G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ}
variable {B : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}

def avoid (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) (k m : ℕ)
    (N B : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) : Filter ℕ where
  sets := {Z | ∃ (D : ℕ) (V : ℕ → Finset Poly),Budget k V ∧
    ∀ n,D≤ N (level n) → pos n+D+m≤ B (level n) →
      Miss G m (N (level n)) (B (level n)) (V (N (level n))) (A (level n)) (Q (level n)) → n∈Z}
  univ_sets := ⟨0,_,free k,fun _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro Z Y ⟨D,V,b,h⟩ e
    exact ⟨D,V,b,fun n l p t => e (h n l p t)⟩
  inter_sets := by
    rintro Z Y ⟨D,V,b,h⟩ ⟨E,W,c,g⟩
    refine ⟨max D E,_,b.union c,?_⟩
    intro n f p t
    exact ⟨h n (by omega) (by omega) ⟨t.1,fun i e z a => t.2 i e z (mem_union_left _ a)⟩,
      g n (by omega) (by omega) ⟨t.1,fun i e z a => t.2 i e z (mem_union_right _ a)⟩⟩

theorem stable (r : Represents G m N B A Q) (f : ¬Covers G k m) :
    SigmaChord.Stable advance (avoid G k m N B A Q) := by
  constructor
  · rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    rintro ⟨D,V,v,p⟩
    obtain ⟨n,L,b,c,t⟩ := escape f v D
    obtain ⟨j,i,y,w⟩ := r n L (V n) t
    have x : level (Nat.pair j 0)=j := by simp [level]
    exact p (Nat.pair j 0) (by rwa [x,i]) (by simpa [x,y,pos] using c) (by rwa [x,i,y])
  rintro Z ⟨D,V,v,p⟩
  apply Filter.mem_map.mpr
  refine ⟨D+1,V,v,?_⟩
  intro n l e t
  have x : level (advance n)=level n := by simp [advance,level]
  have y : pos (advance n)=pos n+1 := by simp [advance,pos]
  exact p (advance n) (by rw [x];omega) (by rw [x,y];omega) (by rwa [x])

#print axioms stable
end
end SigmaKey

/-! For any prescribed finite observations one short list of equations meets all sufficiently long prime chains. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}
open SigmaChord (Tag Chain Returns view raw data)
variable {d m : ℕ}
local notation "obs" => column u τ a q
open MvPolynomial
open SigmaTables (plain)
variable {P : MvPolynomial (Fin 5) (constants l)}
open SigmaChord (shift advance sample level pos read_sample)
variable {k L M i j : ℕ} {V W : ℕ → Finset Poly}
variable {G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ}
variable {B : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}

lemma cut (c : SigmaSieve.Chain M L a q) (e : i+j≤ L) :
    SigmaSieve.Chain M j (shift a i) (shift q i) := by
  refine ⟨fun t g => c.1 (i+t) (by omega),?_⟩
  intro t g
  simpa only [shift,←Nat.add_assoc] using c.2 (i+t) (by omega)

theorem cover [Fintype J] (g : Observable G) (k m : ℕ) : Covers G k m := by
  by_contra f
  obtain ⟨N,B,A,Q,r⟩ := select G m
  obtain ⟨u,h,e⟩ := SigmaChord.recurrent (stable r f)
  have l : Tendsto (N ∘ level) u atTop := by
    apply tendsto_atTop.2
    intro D
    exact h ⟨D,_,free k,fun _ s _ _ => s⟩
  have w : Run u (N ∘ level) advance (sample A) (sample Q) := by
    intro j
    apply h
    refine ⟨j,_,free k,?_⟩
    intro n _ b t
    change SigmaSieve.Chain _ _ _ _
    rw [read_sample,read_sample]
    exact cut t.1 (by omega)
  obtain ⟨V,v,b⟩ := point g w l e k
  have z : ∀ᶠ i in u,∀ p∈V ((N ∘ level) i),
      ¬Hit (G (view advance (sample A) i) (view advance (sample Q) i)) p := by
    apply h
    refine ⟨0,V,v,?_⟩
    intro n _ a t
    change ∀ p∈V (N (level n)),¬Hit (G _ _) p
    rw [read_sample,read_sample]
    exact t.2 _ (by omega)
  obtain ⟨i,⟨p,hp,a⟩,t⟩ := (b.and z).exists
  exact t p hp a

#print axioms cut
#print axioms cover
end
end SigmaKey

/-! Signed differences of states and prime coordinates are algebraic observables. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}
open SigmaChord (Tag Chain Returns view raw data)
variable {d m : ℕ}
local notation "obs" => column u τ a q
open MvPolynomial
open SigmaTables (plain)
variable {P : MvPolynomial (Fin 5) (constants l)}
open SigmaChord (shift advance sample level pos read_sample)
variable {k L M i j : ℕ} {V W : ℕ → Finset Poly}
open SigmaRank (Available find_tag readAt Difference)

def signed (m : ℕ) (a q : ℕ → ℕ) (e : Difference (m+1)) : ℚ :=
  (readAt q a e.1:ℚ)-readAt q a e.2

lemma read (l : Tendsto N u atTop) (t : SigmaRank.Tag (m+1)) :
    liftQ u (fun i => (readAt (view τ q i) (view τ a i) t : ℚ))∈
      adjoin (constants l) (Set.range obs) := by
  have h (z : Tag) : obs z∈adjoin (constants l) (Set.range obs) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)
  cases t with
  | zero =>
    change liftQ u (fun _ => ((0:ℕ):ℚ))∈_
    simp only [Nat.cast_zero]
    exact (show liftQ u 0∈adjoin (constants l) (Set.range obs) by rw [map_zero];exact zero_mem _)
  | base j => exact h (.right j)
  | cofactor j => exact h (.left j)
  | entry j =>
    let f := fun i => (view τ a i j:ℚ)
    let g := fun i => (view τ q i j:ℚ)
    simp only [readAt,SigmaRank.state,Nat.cast_mul,Nat.cast_pow]
    change liftQ u (f*g^2)∈_
    rw [map_mul,map_pow]
    exact mul_mem (h (.left j)) (pow_mem (h (.right j)) _)

theorem signed_observable (m : ℕ) : Observable (signed m) := by
  intro u N τ a q l _ j
  let x := fun t : SigmaRank.Tag (m+1) => fun i => (readAt (view τ q i) (view τ a i) t:ℚ)
  apply IntermediateField.le_acl
  change liftQ u (x j.1-x j.2)∈_
  rw [map_sub]
  exact sub_mem (read l _) (read l _)

#print axioms read
#print axioms signed_observable
end
end SigmaKey

/-! On one window a single equation applies to every five signed differences, with no exceptional chains. -/

namespace SigmaKey
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constantField constants)
open SigmaGenericPair (variableAt)
open IntermediateField
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {x : U u} {z : I → U u} {y : J → U u} {T : Set (U u)}
open SigmaChord (Tag Chain Returns view raw data)
variable {d m : ℕ}
local notation "obs" => column u τ a q
open MvPolynomial
open SigmaTables (plain)
variable {P : MvPolynomial (Fin 5) (constants l)}
open SigmaChord (shift advance sample level pos read_sample)
variable {k L M i j : ℕ} {V W : ℕ → Finset Poly}
open SigmaRank (Available find_tag readAt Difference)

theorem five_differences (k m : ℕ) :
    ∃ L D T : ℕ,m< L ∧ ∀ n≥ T,∃ S : Finset (MvPolynomial (Fin 5) ℚ),S.card^k≤ n ∧
    (∀ p∈S,p≠0 ∧ p.totalDegree≤ D) ∧
    ∀ a q : ℕ → ℕ,
      (∀ i≤ L,(a i).Prime ∧ (q i).Prime ∧ a i≠q i ∧ a i%12=1 ∧ q i%3=2 ∧
        n< a i ∧ n< q i ∧ a i*q i^2≤ n^5) →
      (∀ i< L,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
      ∃ i,i+m≤ L ∧ ∃ p∈S,∀ x y : Fin 5 → ℕ,
        (∀ t,Available m (shift q i) (shift a i) (x t)) →
        (∀ t,Available m (shift q i) (shift a i) (y t)) →
        eval (fun t => (x t:ℚ)-y t) p=0 := by
  obtain ⟨L,D,b,h⟩ := cover (signed_observable m) k m
  obtain ⟨T,w⟩ := eventually_atTop.1 h
  refine ⟨L,D,T,b,fun n g => ?_⟩
  obtain ⟨S,c,d,f⟩ := w n g
  refine ⟨S,c,d,fun a q r s => ?_⟩
  obtain ⟨i,t,p,e,z⟩ := f a q ⟨r,s⟩
  refine ⟨i,t,p,e,fun x y v u => ?_⟩
  choose l hl using fun j => find_tag (v j)
  choose r hr using fun j => find_tag (u j)
  simpa only [Function.comp_def,signed,hl,hr] using z (fun j => (l j,r j))

#print axioms five_differences
end
end SigmaKey
