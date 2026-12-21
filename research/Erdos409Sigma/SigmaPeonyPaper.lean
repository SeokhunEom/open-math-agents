import SigmaTulipPaper
import SigmaTriSamples
import SigmaDoublePick
import SigmaTablesRelation

/-! One refinement for arbitrary independent copies of arbitrary finite prefixes. -/

/-! A tuple independent over the lookup field is generic even inside a fibre of arbitrary listed labels. -/

namespace SigmaPeony
noncomputable section
open Filter Finset
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaLookup (lookup Small rate_top)
open SigmaTables (plain no_relation coords constants)
open SigmaPaint (point)
open SigmaTri (Sample Entry witness deg refineRows Choice index)
open SigmaCopies (pull pull_at)
open MvPolynomial
variable {u v : Ultrafilter ℕ} {N W : ℕ → ℕ} {l : Tendsto N u atTop}
variable {H J : Type} {f : ℕ → H → ℕ} {c : ℕ → J} {d k n m : ℕ}
variable {X : Set ℕ}

def Rich (f : ℕ → H → ℕ) (X : Set ℕ) (d : ℕ) : Prop :=
  ∀ p : MvPolynomial H ℚ,p∈restrictDegree H ℚ d → p≠0 →
    ∃ i∈X,aeval (point (f i)) p≠0

theorem fibre [Fintype H] (g : AlgebraicIndependent (lookup l plain) (coords u f))
    (s : Small u N plain c) (w : X∈u) (d : ℕ) :
    ∀ᶠ i in u,Rich f {j | j∈X ∧ c j=c i} d := by
  by_contra z
  let Bad (t : J) (p : MvPolynomial H ℚ) := p∈restrictDegree H ℚ d ∧ p≠0 ∧
    ∀ i∈X,c i=t → aeval (point (f i)) p=0
  let P := fun t => if h : ∃ p,Bad t p then h.choose else 0
  apply no_relation (P:=fun i => P (c i)) (d:=d) g (s.map P)
  filter_upwards [Ultrafilter.eventually_not.mpr z,
    (show ∀ᶠ i in u,i∈X from Ultrafilter.mem_coe.mpr w)] with i a b
  have r : ∃ p,Bad (c i) p := by
    unfold Rich at a
    push Not at a
    obtain ⟨p,e,y,h⟩ := a
    exact ⟨p,e,y,fun j t v => h j ⟨t,v⟩⟩
  have t : Bad (c i) (P (c i)) := by
    rw [show P (c i)=r.choose from dite_eq_left r]
    exact r.choose_spec
  exact ⟨t.1,t.2.1,t.2.2 _ b rfl⟩

#print axioms Rich
#print axioms fibre
end
end SigmaPeony

/-! Record common bounded information and independent inputs using finite prefixes. -/

namespace SigmaPeony
noncomputable section
open Filter Finset
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaLookup (lookup Small rate_top)
open SigmaTables (plain no_relation coords constants)
open SigmaPaint (point)
open SigmaTri (Sample Entry witness deg refineRows Choice index)
open SigmaCopies (pull pull_at)
open MvPolynomial
variable {u v : Ultrafilter ℕ} {N W : ℕ → ℕ} {l : Tendsto N u atTop}
variable {H J : Type} {f : ℕ → H → ℕ} {c : ℕ → J} {d k n m : ℕ}
variable {X : Set ℕ}
variable {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)} {t : ℕ → Sample}

def part (y : ℕ → ℕ → ℕ) (k : ℕ) (i : ℕ) (j : Fin k) := y j i

def Bounded (u : Ultrafilter ℕ) (N : ℕ → ℕ) :=
  ∃ X : Set ℕ,X∈u ∧ ∀ n,{i | i∈X ∧ N i=n}.Finite

def label (N W : ℕ → ℕ) (T : Set (U u)) (i : ℕ) := (N i,W i,SigmaTri.tags T i)

structure Data (l : Tendsto N u atTop) (W : ℕ → ℕ) (D : ℕ → Set (U u))
    (y : ℕ → ℕ → ℕ) : Prop where
  bounded : Bounded u N
  listed : Small u N plain W
  finite : ∀ k,(D k).Finite
  mono : Monotone D
  shared : ∀ k,D k⊆constants l
  free : ∀ k,AlgebraicIndependent (lookup l plain) (coords u (part y k))

lemma Data.small (s : Data l W D y) (k : ℕ) :
    Small u N plain (label N W (D k)) := by
  let := (s.finite k).fintype
  apply (SigmaRange.base u N).pair
  apply s.listed.pair
  apply SigmaLookup.tuple
  intro j
  exact SigmaLookup.mem_lookup.mp (SigmaTables.mem_constants.mp (s.shared k j.property)).2

lemma Data.obtain_fibre (s : Data l W D y) (w : X∈u) (d : ℕ) :
    ∃ Y : Set ℕ,Y.Nonempty ∧ Y.Finite ∧ Y⊆X ∧
      (∀ i∈Y,∀ j∈Y,label N W (D d) i=label N W (D d) j) ∧
      ∀ k≤ d,Rich (part y k) Y d := by
  obtain ⟨A,b,g⟩ := s.bounded
  have z : X∩A∈u := inter_mem w b
  have h : ∀ᶠ i in u,∀ k∈range (d+1),
      Rich (part y k) {j | j∈X∩A ∧ label N W (D d) j=label N W (D d) i} d := by
    rw [eventually_all_finset]
    exact fun k _ => fibre (s.free k) (s.small d) z d
  obtain ⟨i,e,t⟩ := ((show ∀ᶠ i in u,i∈X∩A from Ultrafilter.mem_coe.mpr z).and h).exists
  exact ⟨{j | j∈X∩A ∧ label N W (D d) j=label N W (D d) i},⟨i,e,rfl⟩,
    (g (N i)).subset (fun _ p => ⟨p.1.2,(Prod.mk.inj p.2).1⟩),fun _ p => p.1.1,
    fun _ p _ q => p.2.trans q.2.symm,fun k m => t k (mem_range.mpr (Nat.lt_succ_of_le m))⟩

#print axioms part
#print axioms Bounded
#print axioms label
#print axioms Data
#print axioms Data.small
#print axioms Data.obtain_fibre
end
end SigmaPeony

/-! Sample one fibre on which every initial tuple passes every polynomial test up to the prescribed degree. -/

namespace SigmaPeony
noncomputable section
open Filter Finset
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaLookup (lookup Small rate_top)
open SigmaTables (plain no_relation coords constants)
open SigmaPaint (point)
open SigmaTri (Sample Entry witness deg refineRows Choice index)
open SigmaCopies (pull pull_at)
open MvPolynomial
variable {u v : Ultrafilter ℕ} {N W : ℕ → ℕ} {l : Tendsto N u atTop}
variable {H J : Type} {f : ℕ → H → ℕ} {c : ℕ → J} {d k n m : ℕ}
variable {X : Set ℕ}
variable {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)} {t : ℕ → Sample}

def Pass {T : Type} (f : T → H → ℕ) (d : ℕ) :=
  ∀ p : MvPolynomial H ℚ,p∈restrictDegree H ℚ d → p≠0 →
    ∃ i,aeval (point (f i)) p≠0

structure Uniform (N W : ℕ → ℕ) (D : ℕ → Set (U u)) (y : ℕ → ℕ → ℕ)
    (t : Sample) : Prop where
  same : ∀ i j,label N W (D (deg t)) (witness t i)=label N W (D (deg t)) (witness t j)
  test : ∀ k≤ deg t,Pass (part y k ∘ witness t) (deg t)

lemma Data.packet (s : Data l W D y) (w : X∈u) (d : ℕ) :
    ∃ t,Uniform N W D y t ∧ d=deg t ∧ ∀ i,witness t i∈X := by
  obtain ⟨Y,h,g,b,a,r⟩ := s.obtain_fibre w d
  let := g.fintype
  let := h.to_subtype
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=Y)).ne'
  let E := (Fintype.equivFinOfCardEq e).symm
  let f := fun i => (E i).val
  refine ⟨(d,⟨m,f⟩),⟨fun i j => a _ (E i).property _ (E j).property,?_⟩,rfl,
    fun i => b (E i).property⟩
  intro k l p v z
  obtain ⟨i,u,t⟩ := r k l p v z
  obtain ⟨j,j₀⟩ := E.surjective ⟨i,u⟩
  refine ⟨j,?_⟩
  change aeval (point (part y k (E j).val)) p≠0
  rw [j₀]
  exact t

#print axioms Pass
#print axioms Uniform
#print axioms Data.packet
end
end SigmaPeony

/-! Use one refinement for arbitrary tuple lengths and arbitrary numbers of independent copies. -/

namespace SigmaPeony
noncomputable section
open Filter Finset
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaLookup (lookup Small rate_top)
open SigmaTables (plain no_relation coords constants)
open SigmaPaint (point)
open SigmaTri (Sample Entry witness deg refineRows Choice index)
open SigmaCopies (pull pull_at)
open MvPolynomial
variable {u v : Ultrafilter ℕ} {N W : ℕ → ℕ} {l : Tendsto N u atTop}
variable {H J : Type} {f : ℕ → H → ℕ} {c : ℕ → J} {d k n m : ℕ}
variable {X : Set ℕ}
variable {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)} {t : ℕ → Sample}

structure Rows (u v : Ultrafilter ℕ) (N W : ℕ → ℕ) (D : ℕ → Set (U u)) (y : ℕ → ℕ → ℕ)
    (t : ℕ → Sample) : Prop where
  valid : ∀ i, Uniform N W D y (t i)
  high : Tendsto (fun i => deg (t i)) v atTop
  projects : ∀ f : Choice t,Tendsto (index t f) v u

theorem Data.rows (s : Data l W D y) :
    ∃ (v : Ultrafilter ℕ) (t : ℕ → Sample),Rows u v N W D y t := by
  let T := {t : Sample // Uniform N W D y t}
  obtain ⟨t₀,u₀,_⟩ := s.packet (X:=Set.univ) Filter.univ_mem 0
  let : Nonempty T := ⟨⟨t₀,u₀⟩⟩
  obtain ⟨r,e⟩ := exists_surjective_nat T
  let t := fun i => (r i).val
  have : (refineRows u t).NeBot := by
    rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    rintro ⟨X,hx,D,m⟩
    obtain ⟨z,p,q,w⟩ := s.packet hx D
    obtain ⟨i,hi⟩ := e ⟨z,p⟩
    have q' : t i=z := congrArg Subtype.val hi
    apply m i
    · rw [q']
      exact q.le
    rw [q']
    exact w
  refine ⟨Ultrafilter.of (refineRows u t),t,fun i => (r i).property,?_,?_⟩
  · apply tendsto_atTop.2
    intro D
    exact Ultrafilter.of_le _ (show {i | D ≤ deg (t i)}∈refineRows u t from
      ⟨Set.univ,Filter.univ_mem,D,fun _ v _ => v⟩)
  intro f X hx
  exact Ultrafilter.of_le _ (show {i | witness (t i) (f i)∈X}∈refineRows u t from
    ⟨X,Ultrafilter.mem_coe.mp hx,0,fun i _ v => v (f i)⟩)

#print axioms Rows
#print axioms Data.rows
end
end SigmaPeony

/-! Unbounded polynomial tests yield any fixed number of algebraically independent copies. -/

namespace SigmaPeony
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open MvPolynomial SigmaPick
open SigmaPaint (Sparse point)
variable {u : Ultrafilter ℕ} {T : ℕ → Type} {H A : Type} {bound : ℕ → ℕ}

lemma diagonalAt [Countable H] [∀ n,Nonempty (T n)] (l : Tendsto bound u atTop)
    (P : ∀ n, T n → H → Prop)
    (h : ∀ s : Finset H, ∀ᶠ n in u, ∃ x : T n,∀ i ∈ s, P n x i) :
    ∃ f : ∀ n,T n,∀ i,∀ᶠ n in u,P n (f n) i := by
  let := Encodable.ofCountable H
  let W (k : ℕ) := (range k).preimage (@Encodable.encode H _) Encodable.encode_injective.injOn
  let R (n k : ℕ) := ∃ x : T n, ∀ i ∈ W k,P n x i
  let d (n : ℕ) := Nat.findGreatest (R n) (bound n)
  have e (n) : R n (d n) := by
    apply Nat.findGreatest_spec (Nat.zero_le (bound n))
    exact ⟨Classical.arbitrary _,by simp [W]⟩
  choose f hf using e
  refine ⟨f,fun i => ?_⟩
  let k := Encodable.encode i + 1
  filter_upwards [h (W k),l.eventually (eventually_ge_atTop k)] with n b t
  have g : k ≤ d n := Nat.le_findGreatest (show k ≤ bound n from t) (show R n k from b)
  exact hf n i (mem_preimage.mpr (mem_range.mpr g))
open SigmaDouble (diagonalAt)

lemma avoidAt
    (l : Tendsto bound u atTop)
    (x : ℕ → A → ℕ) (y : ∀ n,T n → H → ℕ)
    (v : AlgebraicIndependent ℚ (Z u x)) (h : ∀ᶠ n in u,Pass (y n) (bound n))
    (p : MvPolynomial (H ⊕ A) ℚ) (e : p ≠ 0) :
    ∀ᶠ n in u,∃ i : T n, aeval (Sum.elim (point (y n i)) (point (x n))) p ≠ 0 := by
  filter_upwards [survives x v p e,l.eventually
    (eventually_ge_atTop (sumAlgEquiv ℚ H A p).totalDegree),h] with n b a w
  obtain ⟨i,r⟩ := w _ (specialize_box (point (x n)) p a) b
  exact ⟨i,by rwa [specialize_eval]⟩

variable [Finite H] [Finite A] [∀ n,Nonempty (T n)]

lemma augmentAt (l : Tendsto bound u atTop)
    (x : ℕ → A → ℕ) (y : ∀ n,T n → H → ℕ)
    (v : AlgebraicIndependent ℚ (Z u x)) (h : ∀ᶠ n in u,Pass (y n) (bound n)) :
    ∃ f : ∀ n,T n,AlgebraicIndependent ℚ (Z u (fun n => Sum.elim (y n (f n)) (x n))) := by
  let P := {p : MvPolynomial (H ⊕ A) ℚ // p ≠ 0}
  let W (n : ℕ) (i : T n) (p : P) :=
    aeval (point (Sum.elim (y n i) (x n))) p.val ≠ 0
  have a (s : Finset P) : ∀ᶠ n in u,∃ i,∀ p ∈ s,W n i p := by
    have g : (∏ p ∈ s,p.val) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => p.property
    filter_upwards [avoidAt l x y v h _ g] with n m
    obtain ⟨i,t⟩ := m
    have e : Sum.elim (point (y n i)) (point (x n)) =
        point (Sum.elim (y n i) (x n)) := by
      funext j
      cases j <;> rfl
    rw [e,map_prod] at t
    exact ⟨i,prod_ne_zero_iff.mp t⟩
  obtain ⟨f,b⟩ := diagonalAt l W a
  refine ⟨f,algebraicIndependent_iff.mpr fun p t => ?_⟩
  by_contra r
  rw [lift_eval] at t
  exact (mk_ne_zero.mpr (b ⟨p,r⟩)) t

theorem copiesAt (l : Tendsto bound u atTop)
    (x : ℕ → A → ℕ) (y : ∀ n,T n → H → ℕ)
    (v : AlgebraicIndependent ℚ (Z u x)) (h : ∀ᶠ n in u,Pass (y n) (bound n)) (k : ℕ) :
    ∃ f : Fin k → ∀ n,T n,AlgebraicIndependent ℚ
      (Z u (fun n => Sum.elim (fun p : Fin k × H => y n (f p.1 n) p.2) (x n))) := by
  induction k with
  | zero =>
    let g : (Fin 0 × H) ⊕ A → A := Sum.elim (fun i => Fin.elim0 i.1) id
    have t : Function.Injective g := by
      rintro (⟨i,j⟩|i) (⟨k,l⟩|k) w
      · exact Fin.elim0 i
      · exact Fin.elim0 i
      · exact Fin.elim0 k
      exact congrArg Sum.inr (show i=k from w)
    refine ⟨Fin.elim0,?_⟩
    convert! v.comp g t using 1
    funext z
    rcases z with ⟨i,_⟩|i
    · exact Fin.elim0 i
    rfl
  | succ k ih =>
    obtain ⟨f,b⟩ := ih
    obtain ⟨g,w⟩ := augmentAt l _ y b h
    refine ⟨Fin.cons g f,?_⟩
    convert! w.comp (split k) (split_injective k) using 1
    funext z
    rcases z with ⟨i,j⟩|i
    · cases i using Fin.cases <;> rfl
    rfl

#print axioms avoidAt
#print axioms augmentAt
#print axioms copiesAt
end
end SigmaPeony

/-! All selectors lie over the original ultrafilter, agree on both scales, and share every designated coefficient. -/

namespace SigmaPeony
noncomputable section
open Filter Finset
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaLookup (lookup Small rate_top)
open SigmaTables (plain no_relation coords constants)
open SigmaPaint (point)
open SigmaTri (Sample Entry witness deg refineRows Choice index)
open SigmaCopies (pull pull_at)
open MvPolynomial
variable {u v : Ultrafilter ℕ} {N W : ℕ → ℕ} {l : Tendsto N u atTop}
variable {H J : Type} {f : ℕ → H → ℕ} {c : ℕ → J} {d k n m : ℕ}
variable {X : Set ℕ}
variable {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)} {t : ℕ → Sample}
open SigmaTri (first)
variable {s : Rows u v N W D y t}

lemma Rows.head (s : Rows u v N W D y t) : Tendsto (first t) v u :=
  s.projects (fun _ => 0)

lemma Rows.level (s : Rows u v N W D y t) (f : Choice t) (i : ℕ) :
    N (index t f i)=N (first t i) := (Prod.mk.inj ((s.valid i).same (f i) 0)).1

lemma Rows.scale (s : Rows u v N W D y t) (f : Choice t) (i : ℕ) :
    W (index t f i)=W (first t i) :=
  (Prod.mk.inj (Prod.mk.inj ((s.valid i).same (f i) 0)).2).1

lemma Rows.same (s : Rows u v N W D y t) (g : Monotone D) (f : Choice t)
    {z : U u} (h : z∈D k) : pull (s.projects f) z=pull s.head z := by
  have w (a : ℕ → ℕ) (p : Tendsto a v u) : pull p z=liftQ v (z.rep ∘ a) := by
    rw [←SigmaCopies.pull_mk,mk_rep]
  rw [w _ (s.projects f),w _ s.head]
  apply mk_eq_mk.mpr
  filter_upwards [s.high.eventually (eventually_ge_atTop k)] with i d
  have e := (Prod.mk.inj (Prod.mk.inj ((s.valid i).same (f i) 0)).2).2
  exact congrFun e ⟨z,g d h⟩

theorem Rows.free (s : Rows u v N W D y t) (k m : ℕ) :
    ∃ p : Fin m → Choice t, AlgebraicIndependent ℚ
      (fun b : Fin m × Fin k =>
        pull (s.projects (p b.1)) (SigmaUltralog.N u (y b.2))) := by
  let X : ℕ → Empty → ℕ := fun _ e => e.elim
  let F i := part y k ∘ witness (t i)
  have r : ∀ᶠ i in v, Pass (F i) (deg (t i)) :=
    (s.high.eventually (eventually_ge_atTop k)).mono fun i h => (s.valid i).test _ h
  obtain ⟨p,e⟩ := copiesAt s.high X F algebraicIndependent_empty_type r m
  refine ⟨p,?_⟩
  have b := e.comp Sum.inl Sum.inl_injective
  convert! b using 1
  funext i
  exact pull_at (s.projects (p i.1)) (y i.2)

#print axioms Rows.head
#print axioms Rows.level
#print axioms Rows.scale
#print axioms Rows.same
#print axioms Rows.free
end
end SigmaPeony
