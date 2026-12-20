import SigmaLimePaper

/-! A subpower menu of equations in four signed differences, uniform across every prime chain at quintic height. -/

/-! A bound on algebraically independent coordinates passes to their whole algebraic closure. -/

namespace SigmaFir
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open IntermediateField
open SigmaTables (plain)
open SigmaLime (move raw Index Tables)
open SigmaLookup (lookup)
open SigmaChord (view)
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {d m i : ℕ}

open KaehlerDifferential OAI.NumberTheory.Transcendence.Fields

lemma reduce {K : Type} [Field K] [Algebra K (U u)] (x : I → U u)
    (h : ∀ s : Fin (d+1) → I,¬AlgebraicIndependent K (x ∘ s)) :
    ∃ (J : Type) (_ : Fintype J) (p : J → I),Fintype.card J≤ d ∧
      dSpan K (Set.range (x ∘ p))=dSpan K (Set.range x) := by
  let w := D K (U u) ∘ x
  obtain ⟨J,p,_,e,b⟩ := exists_linearIndependent' (U u) w
  have f : ∀ t : Fin (d+1) → J,¬Function.Injective t := by
    intro t j
    apply h (p ∘ t)
    exact ai_iff_li_differential.mpr (b.comp _ j)
  have k : Finite J := by
    by_contra! g
    exact f _ ((Infinite.natEmbedding J).injective.comp (Fin.val_injective (n:=d+1)))
  let _ := Fintype.ofFinite J
  refine ⟨J,inferInstance,p,?_,?_⟩
  · by_contra! g
    obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (d+1)) ≤ Fintype.card J by rw [Fintype.card_fin]; omega)
    exact f t t.injective
  simp only [dSpan,←Set.range_comp]
  exact e

lemma dependent {K : Type} [Field K] [Algebra K (U u)] (x : I → U u)
    (h : ∀ s : Fin (d+1) → I,¬AlgebraicIndependent K (x ∘ s))
    (z : Fin (d+1) → U u) (g : ∀ i,z i∈(adjoin K (Set.range x)).acl) :
    ¬AlgebraicIndependent K z := by
  obtain ⟨J,_,p,a,b⟩ := reduce x h
  intro t
  let V := Submodule.span (U u) (Set.range (D K (U u) ∘ (x ∘ p)))
  have ve : V=dSpan K (Set.range x) := by
    rw [←b,dSpan,←Set.range_comp]
  have mem (i) : D K (U u) (z i)∈V := by
    rw [ve,mem_dSpan]
    exact g i
  let f : Fin (d+1) → V := fun i => ⟨_,mem i⟩
  have r : LinearIndependent (U u) f :=
    LinearIndependent.of_comp V.subtype (ai_iff_li_differential.mp t)
  have c : finrank (U u) V≤ d := by
    exact (finrank_range_le_card (R:=U u) (D K (U u) ∘ (x ∘ p))).trans a
  have : FiniteDimensional (U u) V := by
    exact Module.Finite.span_of_finite (U u) (Set.finite_range (D K (U u) ∘ (x ∘ p)))
  have z₀ := r.fintype_card_le_finrank
  rw [Fintype.card_fin] at z₀
  omega

#print axioms reduce
#print axioms dependent
end
end SigmaFir

/-! Coefficients over unrestricted tables yield short lists of polynomials of bounded degree. -/

namespace SigmaFir
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open IntermediateField
open SigmaTables (plain)
open SigmaLime (move raw Index Tables)
open SigmaLookup (lookup)
open SigmaChord (view)
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {d m i : ℕ}
open MvPolynomial
variable {P : MvPolynomial (Fin d) (lookup l plain)}

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℚ

def specialize (P : MvPolynomial (Fin d) (lookup l plain)) (i : ℕ) : Poly d :=
  ∑ t∈P.support,monomial t ((P.coeff t).val.rep i)

lemma short (P : MvPolynomial (Fin d) (lookup l plain)) :
    SigmaLookup.Small u N plain (specialize P) := by
  let f (i : ℕ) (t : P.support) := (P.coeff t.val).val.rep i
  have g : SigmaLookup.Small u N plain f := by
    apply SigmaLookup.tuple
    exact fun t => SigmaLookup.mem_lookup.mp (P.coeff t.val).property
  let b (x : P.support → ℚ) : Poly d := ∑ t∈P.support.attach,monomial t.val (x t)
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
end SigmaFir

/-! One equation specializes to every tuple in a fixed window. -/

namespace SigmaFir
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open IntermediateField
open SigmaTables (plain)
open SigmaLime (move raw Index Tables)
open SigmaLookup (lookup)
open SigmaChord (view)
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {d m i : ℕ}
open MvPolynomial
variable {P : MvPolynomial (Fin d) (lookup l plain)}

lemma evaluate (P : MvPolynomial (Fin d) (lookup l plain)) (v : ℕ → Fin d → ℚ) :
    liftQ u (fun i => eval (v i) (specialize P i))=aeval (fun j => liftQ u (fun i => v i j)) P := by
  let f (j : Fin d) (i : ℕ) := v i j
  let C (t : Fin d →₀ ℕ) := (P.coeff t).val.rep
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

def Hit (v : J → ℚ) (p : Poly d) := ∀ s : Fin d → J,eval (v ∘ s) p=0

lemma common [Fintype J] (v : ℕ → J → ℚ)
    (h : ∀ s : Fin d → J,¬AlgebraicIndependent (lookup l plain)
      (fun j => liftQ u (fun i => v i (s j)))) :
    ∃ (F : ℕ → Poly d) (D : ℕ),SigmaLookup.Small u N plain F ∧
      ∀ᶠ i in u,F i≠0 ∧ (F i).totalDegree≤ D ∧ Hit (v i) (F i) := by
  let y (s : Fin d → J) (j : Fin d) := liftQ u (fun i => v i (s j))
  have b (s : Fin d → J) : ∃ P : MvPolynomial (Fin d) (lookup l plain),P≠0 ∧ aeval (y s) P=0 := by
    have r := h s
    rw [algebraicIndependent_iff] at r
    push Not at r
    obtain ⟨P,p,q⟩ := r
    exact ⟨P,q,p⟩
  choose P p q using b
  let A := ∏ s,P s
  obtain ⟨D,deg⟩ := degree_bound (show A≠0 from prod_ne_zero_iff.mpr (fun s _ => p s))
  have w (s : Fin d → J) : ∀ᶠ i in u,eval (v i ∘ s) (specialize A i)=0 := by
    apply mk_eq_zero.mp
    change liftQ u (fun i => eval (v i ∘ s) (specialize A i))=0
    rw [evaluate]
    change aeval (y s) (∏ t,P t)=0
    rw [map_prod]
    exact prod_eq_zero (mem_univ s) (q s)
  refine ⟨_,D,short A,?_⟩
  filter_upwards [deg,eventually_all.mpr w] with i g e
  exact ⟨g.1,g.2,e⟩

#print axioms evaluate
#print axioms common
end
end SigmaFir

/-! Finite unions of short menus fit the same relaxed exponent. -/

namespace SigmaFir
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open IntermediateField
open SigmaTables (plain)
open SigmaLime (move raw Index Tables)
open SigmaLookup (lookup)
open SigmaChord (view)
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {d m i : ℕ}
open MvPolynomial
variable {P : MvPolynomial (Fin d) (lookup l plain)}
open SigmaChord (shift advance sample level pos read_sample)
variable {k L M j : ℕ} {V W : ℕ → Finset (Poly d)}
variable {G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ}

def Proper (D : ℕ) (S : Finset (Poly d)) := ∀ p∈S,p≠0 ∧ p.totalDegree≤ D

def Budget (k : ℕ) (V : ℕ → Finset (Poly d)) :=
  ∃ C D : ℕ,∀ᶠ n in atTop,(V n).card^(k+1)≤ C*n ∧ Proper D (V n)

lemma free (k : ℕ) : Budget (d:=d) k (fun _ => ∅) := by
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

def Miss (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) (m n L : ℕ) (S : Finset (Poly d))
    (a q : ℕ → ℕ) :=
  SigmaSieve.Chain n L a q ∧ ∀ i,i+m≤ L → ∀ p∈S,¬Hit (G (shift a i) (shift q i)) p

def Represents (d : ℕ) (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) (m : ℕ)
    (N B : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) :=
  ∀ (n L : ℕ) (S : Finset (Poly d)),(∃ a q,Miss G m n L S a q) →
    ∃ r,N r=n ∧ B r=L ∧ Miss G m n L S (A r) (Q r)

lemma select (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) (m : ℕ) :
    ∃ N B A Q,Represents d G m N B A Q := by
  obtain ⟨f,h⟩ := exists_surjective_nat (ℕ × ℕ × Finset (Poly d))
  have w (n L : ℕ) (S : Finset (Poly d)) (p : ∃ a q,Miss G m n L S a q) :
      ∃ a q,Miss G m n L S a q := p
  choose! a q e using w
  refine ⟨fun r => (f r).1,fun r => (f r).2.1,fun r => a (f r).1 (f r).2.1 (f r).2.2,
    fun r => q (f r).1 (f r).2.1 (f r).2.2,?_⟩
  intro n L S p
  obtain ⟨r,g⟩ := h (n,L,S)
  exact ⟨r,by simpa [g] using e n L S p⟩

def Covers (d : ℕ) (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) (k m : ℕ) :=
  ∃ L D : ℕ,m< L ∧ ∀ᶠ n in atTop,∃ S : Finset (Poly d),S.card^k≤ n ∧ Proper D S ∧
    ∀ a q,SigmaSieve.Chain n L a q →
      ∃ i,i+m≤ L ∧ ∃ p∈S,Hit (G (shift a i) (shift q i)) p

lemma escape (f : ¬Covers d G k m) (v : Budget k V) (D : ℕ) :
    ∃ n L,D≤ n ∧ D+m≤ L ∧ ∃ a q,Miss G m n L (V n) a q := by
  obtain ⟨d,h⟩ := v.bound
  by_contra! b
  refine f ⟨D+m+1,d,by omega,?_⟩
  filter_upwards [h,eventually_ge_atTop D] with n g y
  refine ⟨V n,g.1,g.2,?_⟩
  intro a q c
  by_contra! z
  exact b n _ y (Nat.le_succ _) a q ⟨c,z⟩

#print axioms free
#print axioms Budget.union
#print axioms Budget.bound
#print axioms select
#print axioms escape
end
end SigmaFir

/-! Avoiding all common equations would give a stable family of samples. -/

namespace SigmaFir
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open IntermediateField
open SigmaTables (plain)
open SigmaLime (move raw Index Tables)
open SigmaLookup (lookup)
open SigmaChord (view)
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {d m i : ℕ}
open MvPolynomial
variable {P : MvPolynomial (Fin d) (lookup l plain)}
open SigmaChord (shift advance sample level pos read_sample)
variable {k L M j : ℕ} {V W : ℕ → Finset (Poly d)}
variable {G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ}
variable {B : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}

def avoid (d : ℕ) (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) (k m : ℕ)
    (N B : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) : Filter ℕ where
  sets := {Z | ∃ (D : ℕ) (V : ℕ → Finset (Poly d)),Budget k V ∧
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

theorem stable (r : Represents d G m N B A Q) (f : ¬Covers d G k m) :
    SigmaChord.Stable advance (avoid d G k m N B A Q) := by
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

theorem paths (w : (u : Filter ℕ)≤ avoid d G k m N B A Q) :
    SigmaCedar.Paths u (N ∘ level) (view advance (sample Q)) (view advance (sample A)) := by
  constructor
  · apply tendsto_atTop.2
    intro D
    exact w ⟨D,_,free k,fun _ s _ _ => s⟩
  intro j
  apply w
  refine ⟨j,_,free k,?_⟩
  intro n _ b t
  change SigmaSieve.Chain _ _ _ _
  rw [read_sample,read_sample]
  exact SigmaKey.cut t.1 (by omega)

#print axioms stable
#print axioms paths
end
end SigmaFir

/-! Specialize algebraic dependence on one finite window at the witness position. -/

namespace SigmaFir
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open IntermediateField
open SigmaTables (plain)
open SigmaLime (move raw Index Tables)
open SigmaLookup (lookup)
open SigmaChord (view)
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {d m i : ℕ}
open MvPolynomial
variable {P : MvPolynomial (Fin d) (lookup l plain)}
open SigmaChord (shift advance sample level pos read_sample)
variable {k L M j : ℕ} {V W : ℕ → Finset (Poly d)}
variable {G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ}

def Local (m : ℕ) (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) :=
  ∀ {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} (l : Tendsto N u atTop) (i : ℕ) (j : J),
    liftQ u (fun n => G (view τ a (τ^[i] n)) (view τ q (τ^[i] n)) j)∈
      (adjoin (Tables l) (Set.range (move u τ (raw (m+1) τ a q) i))).acl

lemma point [Fintype J] (g : Local m G) (l : Tendsto N u atTop)
    (h : ¬SigmaLime.Rich l τ a q (m+1) i) (k : ℕ) :
    ∃ V : ℕ → Finset (Poly 4),Budget k V ∧ ∀ᶠ n in u,∃ p∈V (N n),
      Hit (G (view τ a (τ^[i] n)) (view τ q (τ^[i] n))) p := by
  let v := fun n => G (view τ a (τ^[i] n)) (view τ q (τ^[i] n))
  have f (s : Fin 4 → J) : ¬AlgebraicIndependent (lookup l plain)
      (fun j => liftQ u (fun n => v n (s j))) :=
    dependent (d:=3) (K:=Tables l) (move u τ (raw (m+1) τ a q) i)
      (fun t r => h ⟨t,r⟩) _ (fun j => g l i (s j))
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
end SigmaFir

/-! A single short menu catches all choices of four local observables in one common window. -/

namespace SigmaFir
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open IntermediateField
open SigmaTables (plain)
open SigmaLime (move raw Index Tables)
open SigmaLookup (lookup)
open SigmaChord (view)
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {d m i : ℕ}
open MvPolynomial
variable {P : MvPolynomial (Fin d) (lookup l plain)}
open SigmaChord (shift advance sample level pos read_sample)
variable {k L M j : ℕ} {V W : ℕ → Finset (Poly d)}
variable {G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ}
variable {B : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}

theorem cover [Fintype J] (g : Local m G) (k : ℕ) : Covers 4 G k m := by
  by_contra f
  obtain ⟨N,B,A,Q,r⟩ := select (d:=4) G m
  have b := stable r f
  have a : ∀ n,(N ∘ level) (advance n)=(N ∘ level) n := by
    simp [advance,level]
  obtain ⟨u,h,i,v⟩ := SigmaLime.drop b a (fun _ e => paths e) (m+1)
  obtain ⟨V,d,y⟩ := point g (paths h).top v k
  have z : ∀ᶠ n in Filter.map (advance^[i]) (u : Filter ℕ),∀ p∈V ((N ∘ level) n),
      ¬Hit (G (view advance (sample A) n) (view advance (sample Q) n)) p := by
    apply b.iterate h i
    refine ⟨0,V,d,?_⟩
    intro n _ a t
    change ∀ p∈V (N (level n)),¬Hit (G _ _) p
    rw [read_sample,read_sample]
    exact t.2 _ (by omega)
  obtain ⟨n,⟨p,hp,e⟩,t⟩ := (y.and (Filter.eventually_map.mp z)).exists
  have e₀ : (N ∘ level) (advance^[i] n)=(N ∘ level) n := by
    clear t hp e y v z
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',a,ih]
  rw [e₀] at t
  exact t p hp e

#print axioms cover
end
end SigmaFir

/-! Signed differences of bases, cofactors and states are local observables. -/

namespace SigmaFir
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open IntermediateField
open SigmaTables (plain)
open SigmaLime (move raw Index Tables)
open SigmaLookup (lookup)
open SigmaChord (view)
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {d m i : ℕ}
open MvPolynomial
variable {P : MvPolynomial (Fin d) (lookup l plain)}
open SigmaChord (shift advance sample level pos read_sample)
variable {k L M j : ℕ} {V W : ℕ → Finset (Poly d)}
variable {G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ}
open SigmaRank (Available find_tag readAt Difference)
local notation "obs" => move u τ (raw (m+1) τ a q) i

lemma read (l : Tendsto N u atTop) (t : SigmaRank.Tag (m+1)) :
    liftQ u (fun n => (readAt (view τ q (τ^[i] n)) (view τ a (τ^[i] n)) t : ℚ))∈
      adjoin (Tables l) (Set.range obs) := by
  have h (z : Index (m+1)) : obs z∈adjoin (Tables l) (Set.range obs) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)
  cases t with
  | zero =>
    change liftQ u (fun _ => ((0:ℕ):ℚ))∈_
    simp only [Nat.cast_zero]
    exact (show liftQ u 0∈adjoin (Tables l) (Set.range obs) by rw [map_zero];exact zero_mem _)
  | base j => exact h (j,false)
  | cofactor j => exact h (j,true)
  | entry j =>
    let f := fun n => (view τ a (τ^[i] n) j:ℚ)
    let g := fun n => (view τ q (τ^[i] n) j:ℚ)
    simp only [readAt,SigmaRank.state,Nat.cast_mul,Nat.cast_pow]
    change liftQ u (f*g^2)∈_
    rw [map_mul,map_pow]
    exact mul_mem (h (j,true)) (pow_mem (h (j,false)) _)

theorem signed_observable (m : ℕ) : Local m (SigmaKey.signed m) := by
  intro u N τ a q l i j
  let x := fun t : SigmaRank.Tag (m+1) => fun n => (readAt (view τ q (τ^[i] n)) (view τ a (τ^[i] n)) t:ℚ)
  apply IntermediateField.le_acl
  change liftQ u (x j.1-x j.2)∈_
  rw [map_sub]
  exact sub_mem (read (i:=i) l _) (read (i:=i) l _)

#print axioms read
#print axioms signed_observable
end
end SigmaFir

/-! Every four signed differences in one window satisfy a common nonzero equation from a short menu. -/

namespace SigmaFir
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open IntermediateField
open SigmaTables (plain)
open SigmaLime (move raw Index Tables)
open SigmaLookup (lookup)
open SigmaChord (view)
variable {u : Ultrafilter ℕ} {N τ a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {d m i : ℕ}
open MvPolynomial
variable {P : MvPolynomial (Fin d) (lookup l plain)}
open SigmaChord (shift advance sample level pos read_sample)
variable {k L M j : ℕ} {V W : ℕ → Finset (Poly d)}
variable {G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ}
open SigmaRank (Available find_tag readAt Difference)
local notation "obs" => move u τ (raw (m+1) τ a q) i

theorem four_differences (k m : ℕ) :
    ∃ L D T : ℕ,m< L ∧ ∀ n≥ T,∃ S : Finset (MvPolynomial (Fin 4) ℚ),S.card^k≤ n ∧
    (∀ p∈S,p≠0 ∧ p.totalDegree≤ D) ∧
    ∀ a q : ℕ → ℕ,
      (∀ i≤ L,(a i).Prime ∧ (q i).Prime ∧ a i≠q i ∧ a i%12=1 ∧ q i%3=2 ∧
        n< a i ∧ n< q i ∧ a i*q i^2≤ n^5) →
      (∀ i< L,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
      ∃ i,i+m≤ L ∧ ∃ p∈S,∀ x y : Fin 4 → ℕ,
        (∀ t,Available m (shift q i) (shift a i) (x t)) →
        (∀ t,Available m (shift q i) (shift a i) (y t)) →
        eval (fun t => (x t:ℚ)-y t) p=0 := by
  obtain ⟨L,D,b,h⟩ := cover (signed_observable m) k
  obtain ⟨T,w⟩ := eventually_atTop.1 h
  refine ⟨L,D,T,b,fun n g => ?_⟩
  obtain ⟨S,c,d,f⟩ := w n g
  refine ⟨S,c,d,fun a q r s => ?_⟩
  obtain ⟨i,t,p,e,z⟩ := f a q ⟨r,s⟩
  refine ⟨i,t,p,e,fun x y v u => ?_⟩
  choose l hl using fun j => find_tag (v j)
  choose r hr using fun j => find_tag (u j)
  simpa only [Function.comp_def,SigmaKey.signed,hl,hr] using z (fun j => (l j,r j))

#print axioms four_differences
end
end SigmaFir
