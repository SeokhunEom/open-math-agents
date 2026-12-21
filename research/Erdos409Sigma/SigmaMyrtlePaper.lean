import SigmaCherryPaper
import SigmaPoplarPaper
import SigmaWrenPaper
import SigmaReefCredit
import SigmaQuotaGrid

/-! Simultaneous corrections of all three primes on sampled trajectories. -/

/-! For each fibre choose a point preserving the longest available initial segment. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}

lemma pick (π M : ℕ → ℕ) (A : ℕ → ℕ → Prop) (i : ℕ) :
    ∃ j,∀ n≤ M i,(∃ k,π k=i ∧ ∀ m< n,A m k) → π j=i ∧ ∀ m< n,A m j := by
  let S := (range (M i+1)).filter (fun n => ∃ k,π k=i ∧ ∀ m< n,A m k)
  by_cases h : S.Nonempty
  · obtain ⟨j,v,t⟩ := (mem_filter.mp (max'_mem S h)).2
    refine ⟨j,fun n a b => ⟨v,?_⟩⟩
    have e := le_max' S n (mem_filter.mpr ⟨mem_range.mpr (by omega),b⟩)
    exact fun m w => t m (w.trans_le e)
  refine ⟨0,fun n a b => ?_⟩
  exact (h ⟨n,mem_filter.mpr ⟨mem_range.mpr (by omega),b⟩⟩).elim

lemma push {P : ℕ → Prop} : (∀ᶠ i in u.map π,P i) ↔ ∀ᶠ j in u,P (π j) := by
  rw [Ultrafilter.coe_map,eventually_map]

#print axioms pick
#print axioms push
end
end SigmaMyrtle

/-! Pass any countable set of eventual conditions to one section of the projection. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}

lemma section_of (l : Tendsto (M ∘ π) u atTop) (h : ∀ n,∀ᶠ i in u,A n i) :
    ∃ r : ℕ → ℕ,(∀ᶠ i in u.map π,π (r i)=i) ∧
      ∀ n,∀ᶠ i in u.map π,A n (r i) := by
  choose r g using pick π M A
  have v (n : ℕ) : ∀ᶠ i in u,∀ m< n,A m i := by
    induction n with
    | zero => exact .of_forall fun _ _ b => (Nat.not_lt_zero _ b).elim
    | succ n ih =>
      filter_upwards [ih,h n] with i a b
      intro m t
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp t) with w|rfl
      · exact a m w
      exact b
  have t (n : ℕ) : ∀ᶠ i in u.map π,π (r i)=i ∧ A n (r i) := by
    apply push.mpr
    filter_upwards [l.eventually (eventually_ge_atTop (n+1)),v (n+1)] with j z e
    have b := g (π j) (n+1) z ⟨j,rfl,e⟩
    exact ⟨b.1,b.2 n (by omega)⟩
  exact ⟨r,(t 0).mono fun _ a => a.1,fun n => (t n).mono fun _ a => a.2⟩

#print axioms section_of
end
end SigmaMyrtle

/-! Detect a linear dependence over negligible heights by a countable set of rational tests. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x y : I → ℕ → ℚ}

def Test [Fintype I] (M : ℕ → ℕ) (x y : I → ℕ → ℚ) (t : I) (n j : ℕ) :=
  y t j≠0 ∧ (∑ i,y i j*x i j)=0 ∧
    ∀ i,height (y i j)≤1/((n:ℝ)+1)*rate M j

def values (u : Ultrafilter ℕ) (x : I → ℕ → ℚ) := fun i => liftQ u (x i)

lemma sum [Fintype I] (c : I → baseField l)
    (e : ∀ i,(c i).val=liftQ u (y i)) :
    ∑ i,c i • values u x i=liftQ u (∑ i,y i*x i) := by
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change (c i).val*liftQ u (x i)=_
  rw [e,map_mul]

lemma test [Fintype I] (h : ¬LinearIndependent (baseField l) (values u x)) :
    ∃ y : I → ℕ → ℚ, ∃ t,∀ n,∀ᶠ j in u,Test M x y t n j := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨c,g,t,v⟩ := h
  let y := fun i => (c i).val.rep
  have e : ∀ i,(c i).val=liftQ u (y i) := fun i => (mk_rep _).symm
  have k : liftQ u (y t) ≠ 0 := by rw [←e];exact fun a => v (Subtype.ext a)
  rw [sum c e] at g
  refine ⟨y,t,fun n => ?_⟩
  have b : ∀ᶠ j in u,∀ i,height (y i j)≤1/((n:ℝ)+1)*rate M j := by
    apply eventually_all.mpr
    intro i
    exact (mem_little.mp (show (c i).val∈Base l from (c i).property)) _ (by positivity)
  filter_upwards [mk_ne_zero.mp k,mk_eq_zero.mp g,b] with j a h₀ z
  exact ⟨a,by simpa only [Finset.sum_apply,Pi.mul_apply] using h₀,z⟩

#print axioms Test
#print axioms values
#print axioms sum
#print axioms test
end
end SigmaMyrtle

/-! The rational tests produce a nontrivial dependence over the height field. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x y : I → ℕ → ℚ}

lemma invalid [Fintype I] (l : Tendsto M u atTop) {t : I}
    (e : ∀ n,∀ᶠ j in u,Test M x y t n j) :
    ¬LinearIndependent (baseField l) (values u x) := by
  have h (i : I) : liftQ u (y i)∈Base l := by
    apply tiny_mk.mpr
    intro ε a
    obtain ⟨n,b⟩ := exists_nat_one_div_lt a
    filter_upwards [e n] with j q
    exact (q.2.2 i).trans (mul_le_mul_of_nonneg_right b.le (Real.log_natCast_nonneg _))
  let c : I → baseField l := fun i => ⟨liftQ u (y i),h i⟩
  have g : ∑ i,c i • values u x i=0 := by
    rw [sum c (y:=y) (fun _ => rfl)]
    apply mk_eq_zero.mpr
    filter_upwards [e 0] with j p
    simpa only [Finset.sum_apply,Pi.mul_apply] using p.2.1
  intro z
  have k : liftQ u (y t) ≠ 0 := mk_ne_zero.mpr ((e 0).mono fun _ a => a.1)
  exact k (congrArg Subtype.val (Fintype.linearIndependent_iff.mp z c g t))

#print axioms invalid
end
end SigmaMyrtle

/-! Project arbitrary finite relations while retaining the other countably many tests. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x y : I → ℕ → ℚ}
variable {V : ℕ → ℕ}

lemma project_top (l : Tendsto M u atTop) (g : ∀ i,V (π i)=M i) :
    Tendsto V (u.map π) atTop := by
  apply tendsto_atTop.2
  intro n
  rw [push]
  simpa only [g] using l.eventually (eventually_ge_atTop n)

theorem finite [Fintype I] (l : Tendsto M u atTop) (g : ∀ i,V (π i)=M i)
    (h : ∀ n,∀ᶠ i in u,A n i)
    (w : ∀ r : ℕ → ℕ,(∀ᶠ i in u.map π,π (r i)=i) → (∀ n,∀ᶠ i in u.map π,A n (r i)) →
      LinearIndependent (baseField (project_top l g))
        (values (u.map π) (fun i => x i ∘ r))) :
    LinearIndependent (baseField l) (values u x) := by
  by_contra b
  obtain ⟨y,t,e⟩ := test b
  have a : Tendsto (V ∘ π) u atTop := by rwa [show V ∘ π=M from funext g]
  obtain ⟨r,j,k⟩ := section_of a (fun n => (h n).and (e n))
  apply invalid (project_top l g) (y:=fun i => y i ∘ r) (t:=t) _ (w r j
    (fun n => (k n).mono fun _ b => b.1))
  intro n
  filter_upwards [j,k n] with i c d
  have z : M (r i)=V i := (g _).symm.trans (congrArg V c)
  simpa only [Test,rate,z,Function.comp_apply] using d.2

#print axioms project_top
#print axioms finite
end
end SigmaMyrtle

/-! A rational test for each finite set of monomials characterizes algebraic independence. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x y : I → ℕ → ℚ}
variable {V : ℕ → ℕ}

def term (x : I → ℕ → ℚ) (m : I →₀ ℕ) := m.prod fun j n => x j^n

lemma term_lift (u : Ultrafilter ℕ) (x : I → ℕ → ℚ) (m : I →₀ ℕ) :
    liftQ u (term x m) = m.prod fun j n => values u x j^n := by
  simp only [term,values,Finsupp.prod,map_prod,map_pow]

lemma term_at (r : ℕ → ℕ) (x : I → ℕ → ℚ) (m : I →₀ ℕ) :
    term (fun i => x i ∘ r) m = term x m ∘ r := by
  funext k
  simp only [Function.comp_apply,term,Finsupp.prod,Finset.prod_apply,Pi.pow_apply]

lemma criterion (l : Tendsto M u atTop) (x : I → ℕ → ℚ) :
    AlgebraicIndependent (baseField l) (values u x) ↔
    ∀ s : Finset (I →₀ ℕ),LinearIndependent (baseField l)
      (values u (fun i : s => term x i.val)) := by
  rw [IntermediateField.ai_iff_li_monomials,linearIndependent_iff_finset_linearIndependent]
  apply forall_congr'
  intro s
  have e : ((fun m : I →₀ ℕ => m.prod fun i n => values u x i^n) ∘
      (Subtype.val : s → I →₀ ℕ))=values u (fun i : s => term x i.val) :=
    funext fun i => (term_lift u x i.val).symm
  rw [e]

#print axioms term
#print axioms term_lift
#print axioms term_at
#print axioms criterion
end
end SigmaMyrtle

/-! A projection retaining the selected countable tests reflects algebraic independence. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x y : I → ℕ → ℚ}
variable {V : ℕ → ℕ}

theorem descend (l : Tendsto M u atTop) (g : ∀ i,V (π i)=M i)
    (h : ∀ n,∀ᶠ i in u,A n i)
    (w : ∀ r : ℕ → ℕ,(∀ᶠ i in u.map π,π (r i)=i) → (∀ n,∀ᶠ i in u.map π,A n (r i)) →
      AlgebraicIndependent (baseField (project_top l g))
        (values (u.map π) (fun i => x i ∘ r))) :
    AlgebraicIndependent (baseField l) (values u x) := by
  apply (criterion l x).mpr
  intro s
  refine finite l g h ?_
  intro r e m
  have y := (criterion (project_top l g) _).mp (w r e m) s
  simpa only [term_at] using y

#print axioms descend
end
end SigmaMyrtle

/-! The input and every nontrivial signed monomial in the two squared primes are algebraically independent. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x y : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q b : ℕ → ℕ} {m n : ℤ}

lemma pair (s : Sample u X M H B p) (miss : ∀ i,¬Squarefree (X i))
    (t : At u X M H B p a q b) (w : m≠0 ∨ n≠0)
    (z : Bool → U u) (g : z true=N u (origin X p)) (r : z false=N u q^m*N u b^n) :
    AlgebraicIndependent (baseField s.top) z := by
  let F := baseField s.top
  let E := axis s.top (origin X p)
  let _ : Algebra F E := (inclusion (axis_lower s.top (origin X p))).toRingHom.toAlgebra
  have : IsScalarTower F E (U u) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have x₀ : AlgebraicIndependent F (fun _ : Unit => z true) :=
    algebraicIndependent_unique_type_iff.mpr (g.symm ▸ SigmaPoplar.independent (large_sample s))
  have y₀ : AlgebraicIndependent E (fun _ : Unit => z false) :=
    algebraicIndependent_unique_type_iff.mpr (r.symm ▸ SigmaPoplar.obstruction s miss t w)
  obtain ⟨P,h⟩ := derivation_of_independent x₀ (fun _ => (1 : U u))
  obtain ⟨D,k⟩ := derivation_of_independent y₀ (fun _ => (1 : U u))
  let Q := D.restrictScalars F
  have e : Q (z true)=0 := by
    rw [g]
    exact D.map_algebraMap ⟨_,axis_mem s.top (origin X p)⟩
  have j : Q (z false)=1 := k ()
  have f : P (z true)=1 := h ()
  apply algebraicIndependent_iff_deriv.mpr
  intro v
  refine ⟨v true • P+(v false-v true*P (z false)) • Q,?_⟩
  intro i
  cases i <;> simp only [Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,e,j,f] <;> ring

#print axioms pair
end
end SigmaMyrtle

/-! Rational representatives for the pair commute with restriction to any chosen section. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x y : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q b : ℕ → ℕ} {m n : ℤ}

def points (a q b : ℕ → ℕ) (m n : ℤ) : Bool → ℕ → ℚ
  | true => fun i => (a i:ℚ)*((q i:ℚ)*(b i:ℚ))^2
  | false => fun i => (q i:ℚ)^m*(b i:ℚ)^n

lemma product (u : Ultrafilter ℕ) (a q b : ℕ → ℕ) (m n : ℤ) :
    values u (points a q b m n) true=N u a*(N u q*N u b)^2 := by
  change liftQ u ((fun i => (a i:ℚ))*((fun i => (q i:ℚ))*(fun i => (b i:ℚ)))^2)=_
  rw [map_mul,map_pow,map_mul]
  rfl

lemma signed (u : Ultrafilter ℕ) (q : ℕ → ℕ) (m : ℤ) :
    liftQ u (fun i => (q i:ℚ)^m)=N u q^m := by
  let y := fun i => (q i:ℚ)
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast,zpow_natCast]
    exact map_pow (liftQ u) y n
  | negSucc n =>
    simp only [zpow_negSucc]
    change liftQ u ((y^(n+1))⁻¹)=_
    rw [liftQ,mk_inv,map_pow]
    rfl

lemma weight (u : Ultrafilter ℕ) (a q b : ℕ → ℕ) (m n : ℤ) :
    values u (points a q b m n) false=N u q^m*N u b^n := by
  rw [←signed,←signed,←map_mul]
  rfl

lemma pull (r a q b : ℕ → ℕ) (m n : ℤ) :
    (fun i => points a q b m n i ∘ r)=points (a ∘ r) (q ∘ r) (b ∘ r) m n := by
  funext i
  cases i <;> rfl

#print axioms points
#print axioms product
#print axioms signed
#print axioms weight
#print axioms pull
end
end SigmaMyrtle

/-! Sample density may be tested on distinct pairs of level and position. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x y : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q b : ℕ → ℕ} {m n : ℤ}
open SigmaGaps (first pos)
open SigmaDense (Full)

def key (M p : ℕ → ℕ) (i : ℕ) := Nat.pair (M i) (p i)

@[simp] lemma fst (M p : ℕ → ℕ) (i : ℕ) : first (key M p i)=M i := by
  simp only [first,key,Nat.unpair_pair]

@[simp] lemma snd (M p : ℕ → ℕ) (i : ℕ) : pos (key M p i)=p i := by
  simp only [pos,key,Nat.unpair_pair]

structure Array (u : Ultrafilter ℕ) (X M H B p : ℕ → ℕ) : Prop where
  chain : SigmaVojta.Orbit.Chain X
  top : Tendsto M u atTop
  full : Full (u.map (key M p)) first
  long : Tendsto H u atTop
  tight : Tendsto B u atTop
  scale : ∀ᶠ i in u,M i=H i^B i
  runs : ∀ᶠ i in u,Run (M i) (H i^(B i+16)) (H i) X (p i)

def Check (X M H B p a q b : ℕ → ℕ) (n i : ℕ) :=
  n≤ H i ∧ n≤ B i ∧ M i=H i^B i ∧ Run (M i) (H i^(B i+16)) (H i) X (p i) ∧
  SigmaPoplar.Split (M i) (H i^(B i+16)) (X (p i)) (a i) (q i) (b i)

lemma Array.check (s : Array u X M H B p) (t : At u X M H B p a q b) :
    ∀ n,∀ᶠ i in u,Check X M H B p a q b n i :=
  fun n => (s.long.eventually (eventually_ge_atTop n)).and
    ((s.tight.eventually (eventually_ge_atTop n)).and (s.scale.and (s.runs.and t)))

#print axioms key
#print axioms fst
#print axioms snd
#print axioms Array
#print axioms Check
#print axioms Array.check
end
end SigmaMyrtle

/-! Restore the full sample conditions after taking one point in each occupied fibre. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x y : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q b : ℕ → ℕ} {m n : ℤ}
open SigmaGaps (first pos)
open SigmaDense (Full)

lemma index (s : Array u X M H B p) (r : ℕ → ℕ)
    (e : ∀ᶠ i in u.map (key M p),key M p (r i)=i)
    (g : ∀ n,∀ᶠ i in u.map (key M p),Check X M H B p a q b n (r i)) :
    ∃ H₁ B₁, Sample (u.map (key M p)) X first H₁ B₁ pos ∧
      At (u.map (key M p)) X first H₁ B₁ pos (a ∘ r) (q ∘ r) (b ∘ r) := by
  let G := fun i => first i=H (r i)^B (r i)
  let H₁ := fun i => if G i then H (r i) else first i
  let B₁ := fun i => if G i then B (r i) else 1
  have h (n : ℕ) : ∀ᶠ i in u.map (key M p),
      Check X first H₁ B₁ pos (a ∘ r) (q ∘ r) (b ∘ r) n i := by
    filter_upwards [e,g n] with i t z
    have d : first i=M (r i) := (congrArg first t).symm.trans (fst ..)
    have f : pos i=p (r i) := (congrArg pos t).symm.trans (snd ..)
    have j : G i := d.trans z.2.2.1
    simpa only [Check,H₁,B₁,ite_eq_left j,d,f,Function.comp_apply] using z
  refine ⟨H₁,B₁,⟨s.chain,project_top s.top (fst M p),s.full,
    tendsto_atTop.2 (fun n => (h n).mono fun _ z => z.1),
    tendsto_atTop.2 (fun n => (h n).mono fun _ z => z.2.1),?_,?_,
    (h 0).mono fun _ z => z.2.2.2.1⟩,(h 0).mono fun _ z => z.2.2.2.2⟩
  · intro i
    by_cases v : G i
    · simpa only [H₁,B₁,ite_eq_left v] using (show first i=H (r i)^B (r i) from v)
    simp only [H₁,B₁,ite_eq_right v,pow_one]
  intro i j w z
  calc i = Nat.pair (first i) (pos i) := (Nat.pair_unpair i).symm
       _ = Nat.pair (first j) (pos j) := by rw [w,z]
       _ = j := Nat.pair_unpair j

#print axioms index
end
end SigmaMyrtle

/-! Even with repeated positions the signed monomial and input are algebraically independent. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x y : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q b : ℕ → ℕ} {m n : ℤ}
open SigmaGaps (first pos)
open SigmaDense (Full)

theorem Array.free (s : Array u X M H B p) (miss : ∀ i,¬Squarefree (X i))
    (t : At u X M H B p a q b) (w : m≠0 ∨ n≠0) :
    AlgebraicIndependent (baseField s.top) (values u (points a q b m n)) := by
  refine descend s.top (fst M p) (s.check t) ?_
  intro r e v
  obtain ⟨H₁,B₁,f,h⟩ := index s r e v
  rw [pull]
  exact pair f miss h w _ ((product ..).trans h.eq.symm) (weight ..)

#print axioms Array.free
end
end SigmaMyrtle

/-! Algebraic independence permits any required auxiliary derivative fixing the sampled input. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x y : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q b : ℕ → ℕ} {m n : ℤ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaContact (source powers Flow)
open SigmaCherry (Movable Sync twice)
variable {F G : Subfield (U u)} {Y : ℕ → ℕ} {z : U u}
variable {D : U u → U u}

theorem Array.movable (s : Array u X M H B p) (miss : ∀ i,¬Squarefree (X i))
    (t : At u X M H B p a q b) (c : F≤ Base s.top) :
    Movable F (N u a) (N u q) (N u b) := by
  intro m n w
  let g := ((m:U u)^2+(n:U u)^2)*(N u q^m*N u b^n)
  let v : Bool → U u := fun j => if j then 0 else g
  obtain ⟨P,h⟩ := derivation_of_independent (s.free miss t w) v
  refine ⟨P.restrictScalars ℚ,fun a => P.map_algebraMap ⟨a.val,c a.property⟩,?_,?_⟩
  · have y := h true
    rw [product] at y
    exact y
  have y := h false
  rw [weight] at y
  exact y

#print axioms Array.movable
end
end SigmaMyrtle

/-! The powers of the sampled input remain independent over each negligible coefficient field. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x y : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q b : ℕ → ℕ} {m n : ℤ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaContact (source powers Flow)
open SigmaCherry (Movable Sync twice)
variable {F G : Subfield (U u)} {Y : ℕ → ℕ} {z : U u}
variable {D : U u → U u}

open Polynomial in
lemma Array.independent (s : Array u X M H B p) (miss : ∀ i,¬Squarefree (X i))
    (t : At u X M H B p a q b) (c : F≤ Base s.top) :
    LinearIndependent F (fun i : ℕ => source (N u a) (N u q) (N u b)^i) := by
  let z := source (N u a) (N u q) (N u b)
  have h := (s.free miss t (m:=1) (n:=0) (.inl one_ne_zero)).transcendental true
  rw [product] at h
  let _ : Algebra F (baseField s.top) :=
    (F.subtype.codRestrict (baseField s.top) (fun x => c x.property)).toAlgebra
  have : IsScalarTower F (baseField s.top) (U u) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have v : Transcendental F z := fun e => h (e.tower_top (baseField s.top))
  have k := (basisMonomials F).linearIndependent.map' (aeval z).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp v))
  simpa only [coe_basisMonomials,monomial_one_right_eq_X_pow,Function.comp_def,
    AlgHom.toLinearMap_apply,map_pow,aeval_X,z] using k

#print axioms Array.independent
end
end SigmaMyrtle

/-! Use the full ambient additive map in the second projection. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x y : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q b : ℕ → ℕ} {m n : ℤ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaContact (source powers Flow)
open SigmaCherry (Movable Sync twice)
variable {F G : Subfield (U u)} {Y : ℕ → ℕ} {z : U u}
variable {D : U u → U u}
open SigmaEcho (Motion Operates Data localRing)
open SigmaWren (square)
open SigmaPlace (prime_nz)
variable {K : Subring (U u)}

def entire (e : Operates F K D) : U u →+ U u where
  toFun x := D x
  map_zero' := by
    have t := e.add 0 0
    rwa [zero_add,eq_comm,add_eq_left] at t
  map_add' := e.add

lemma flow (e : Operates F K D) : Flow F (entire e) :=
  ⟨fun c => ⟨⟨D c.val,e.scalars _ c.property⟩,rfl⟩,e.prod⟩

def Signal (F : Subfield (U u)) (D : U u → U u) (s : U u) :=
  ∃ d : ℤ,d≠0 ∧ d.natAbs≤93312 ∧
    (∃ f∈F,f≠0 ∧ D f=(d:U u)*f) ∧ (∃ g∈F,g≠0 ∧ D g=((d:U u)*s)*g)

lemma signal (e : Operates F K D) {s : F} (h : Sync (entire e) s 93312) :
    Signal F D s.val := by
  obtain ⟨d,i,j,⟨x,n,p⟩,y,m,r⟩ := h
  refine ⟨d,i,j,⟨x.val,x.property,fun z => n (Subtype.ext z),?_⟩,
    y.val,y.property,fun z => m (Subtype.ext z),?_⟩
  · change D x.val=F.subtype ((d:F)*x) at p
    simpa only [map_mul,map_intCast] using! p
  change D y.val=F.subtype ((d:F)*s*y) at r
  simpa only [map_mul,map_intCast] using! r

#print axioms entire
#print axioms flow
#print axioms Signal
#print axioms signal
end
end SigmaMyrtle

/-! At a moving output prime the two rates require simultaneous corrections in the small field. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x y : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q b : ℕ → ℕ} {m n : ℤ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaContact (source powers Flow)
open SigmaCherry (Movable Sync twice)
variable {F G : Subfield (U u)} {Y : ℕ → ℕ} {z : U u}
variable {D : U u → U u}
open SigmaEcho (Motion Operates Data localRing)
open SigmaWren (square)
open SigmaPlace (prime_nz)
variable {K : Subring (U u)}

theorem Array.signal (s : Array u X M H B p) (miss : ∀ i,¬Squarefree (X i))
    (t : At u X M H B p a q b) (g : Data u M a q b Y) (n : z≠0)
    (o : square u a q b Y) (m : Motion G D z a q b Y)
    (c : F≤ Base s.top) (w : F≤ G) (v : z∈F)
    (e : Operates F (localRing G Y) D) : Signal F D z := by
  have r := SigmaWren.dependence s.top g (t.mono fun _ j => j.hq.1.le)
    (t.mono fun _ j => j.hr.1.le) n o m c w v e
  let L : F := ⟨z,v⟩
  have j : entire e (N u a)=(-2*(1+L)) • N u a := by
    rw [Algebra.smul_def]
    change D _=F.subtype (-2*(1+L))*_
    simpa only [map_mul,map_neg,map_ofNat,map_add,map_one] using! m.da
  have h : entire e (N u b)=L • N u b := m.dr
  apply SigmaMyrtle.signal e (s:=L)
  exact twice (flow e) j m.dq h (prime_nz (t.mono fun _ t => t.pa))
    (prime_nz g.pq) (prime_nz g.pr) (s.independent miss t c) r (s.movable miss t c)

#print axioms Array.signal
end
end SigmaMyrtle

/-! Each ordinary sample has full density on its pairs of level and position. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x y : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q b : ℕ → ℕ} {m n : ℤ}
open SigmaGaps (first pos)
open SigmaDense (Full)

lemma start (s : Sample u X M H B p) : Array u X M H B p := by
  refine ⟨s.chain,s.top,?_,s.long,s.tight,.of_forall s.scale,s.runs⟩
  have j : Function.Injective (key M p) := by
    intro i j t
    exact s.inject _ _ (by simpa using congrArg first t) (by simpa using congrArg pos t)
  intro S h w
  have m : {i | key M p i∈S}∈u := by
    apply Ultrafilter.mem_coe.mp
    exact push.mp (show ∀ᶠ i in u.map (key M p),i∈S from Ultrafilter.mem_coe.mpr h)
  apply s.full _ m
  intro k
  filter_upwards [w k] with n g
  intro T a
  have r := g (T.image (key M p)) (by
    intro b e
    obtain ⟨i,t,rfl⟩ := mem_image.mp e
    exact ⟨(a i t).1,(fst ..).trans (a i t).2⟩)
  rwa [card_image_of_injective _ j] at r

#print axioms start
end
end SigmaMyrtle

/-! Products of samples retain density once repetitions are counted just once. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x y : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X : ℕ → ℕ} {H B p a q r y : ℕ → ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : ℕ → Derivation ℚ (U u) (U u)} {G : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}

lemma top (h : ∀ i,Tendsto (H i) u atTop) (v : Ultrafilter ℕ) :
    Tendsto (join H) (together v u) atTop := by
  apply tendsto_atTop.2
  intro n
  apply often.mpr
  exact .of_forall fun i => by simpa only [joined] using (h i).eventually (eventually_ge_atTop n)

theorem collect (h : ∀ i,Array u X M (H i) (B i) (p i)) (v : Ultrafilter ℕ) :
    Array (together v u) X (join fun _ => M) (join H) (join B) (join p) := by
  refine ⟨(h 0).chain,tends v (h 0).top,?_,top (fun i => (h i).long) v,
    top (fun i => (h i).tight) v,?_,?_⟩
  · intro S t
    have k : ∀ᶠ i in v,∀ᶠ j in u,key M (p i) j∈S := by
      have j : ∀ᶠ z in (together v u).map (key (join fun _ => M) (join p)),z∈S :=
        Ultrafilter.mem_coe.mpr t
      simpa only [key,joined] using often.mp (push.mp j)
    obtain ⟨i,e⟩ := k.exists
    exact (h i).full S (Ultrafilter.mem_coe.mp (push.mpr e))
  · exact often.mpr (.of_forall fun i => by simpa only [joined] using (h i).scale)
  exact often.mpr (.of_forall fun i => by simpa only [joined] using (h i).runs)

#print axioms top
#print axioms collect
end
end SigmaMyrtle

/-! The two correcting coefficients are charged the same uniform height allowance. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X : ℕ → ℕ} {H B p a q r y : ℕ → ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : ℕ → Derivation ℚ (U u) (U u)} {G : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology

def Adjust (M : ℕ → ℕ) (C ε : ℝ) (G : Subfield (U u)) (D : U u → U u) (z : U u) :=
  ∃ f∈G,f≠0 ∧ D f=z*f ∧ ∀ᶠ i in u,height (f.rep i)≤ C*(ε*rate M i)

def Response (M : ℕ → ℕ) (C ε : ℝ) (G : Subfield (U u)) (D : U u → U u) (s : U u) :=
  ∃ d : ℤ,d≠0 ∧ d.natAbs≤93312 ∧ Adjust M C ε G D (d:U u) ∧ Adjust M C ε G D ((d:U u)*s)

lemma Adjust.mono {G : Subfield (U u)} {D : U u → U u} {z : U u} {C D₁ ε : ℝ}
    (h : Adjust M C ε G D z) (e : C≤ D₁) (a : 0≤ε) : Adjust M D₁ ε G D z := by
  obtain ⟨f,j,k,m,p⟩ := h
  refine ⟨f,j,k,m,?_⟩
  filter_upwards [p] with i r
  exact r.trans (mul_le_mul_of_nonneg_right e (mul_nonneg a (Real.log_natCast_nonneg _)))

lemma Response.mono {G : Subfield (U u)} {D : U u → U u} {z : U u} {C D₁ ε : ℝ}
    (h : Response M C ε G D z) (e : C≤ D₁) (a : 0≤ε) : Response M D₁ ε G D z := by
  obtain ⟨d,h,v,p,q⟩ := h
  exact ⟨d,h,v,p.mono e a,q.mono e a⟩

#print axioms Adjust
#print axioms Response
#print axioms Adjust.mono
#print axioms Response.mono
end
end SigmaMyrtle

/-! One small correcting coefficient descends to a common height bound. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X : ℕ → ℕ} {H B p a q r y : ℕ → ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : ℕ → Derivation ℚ (U u) (U u)} {G : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology

lemma extract (t : Tendsto (scale M ε) (together v u) atTop) {z : ℕ → U u}
    (h : ∃ f∈family v G ⊓ small t, f≠0 ∧ action v D f=combine v u z*f) :
    ∃ C : ℝ,∀ᶠ i in v,Adjust M C (ε i) (G i) (D i) (z i) := by
  obtain ⟨f,⟨g,b⟩,n,e⟩ := h
  change f∈small t at b
  rw [←SigmaEcho.all f,within t] at b
  obtain ⟨C,hC⟩ := b
  rw [←SigmaEcho.all f,neq] at n
  rw [←SigmaEcho.all f,action_at,←map_mul,SigmaEcho.compare] at e
  refine ⟨C,?_⟩
  filter_upwards [show ∀ᶠ i in v,split f i∈G i from g,hC,n,e] with i j a w k
  exact ⟨split f i,j,w,k,a⟩

#print axioms extract
end
end SigmaMyrtle

/-! Both corrections descend simultaneously and keep the same exponent. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X : ℕ → ℕ} {H B p a q r y : ℕ → ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : ℕ → Derivation ℚ (U u) (U u)} {G : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology

lemma common (t : Tendsto (scale M ε) (together v u) atTop) (p : ∀ i,0<ε i)
    (h : Signal (family v G ⊓ small t) (action v D) (combine v u s)) :
    ∃ C : ℝ,∀ᶠ i in v,Response M C (ε i) (G i) (D i) (s i) := by
  obtain ⟨d,n,k,a,b⟩ := h
  have f : combine v u (fun _ => (d:U u))=(d:U (together v u)) :=
    map_intCast (combine v u) d
  have r : combine v u (fun i => (d:U u)*s i)=(d:U (together v u))*combine v u s := by
    rw [←f,←map_mul]
    rfl
  rw [←r] at b
  rw [←f] at a
  obtain ⟨A,hA⟩ := extract t a
  obtain ⟨B,hB⟩ := extract t b
  refine ⟨max A B,?_⟩
  filter_upwards [hA,hB] with i x y
  exact ⟨d,n,k,x.mono (le_max_left ..) (p i).le,y.mono (le_max_right ..) (p i).le⟩

#print axioms common
end
end SigmaMyrtle

/-! One height multiplier suffices along a family of failures with gains tending to zero. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X : ℕ → ℕ} {H B p a q r y : ℕ → ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : ℕ → Derivation ℚ (U u) (U u)} {G : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology

theorem varying (l : Tendsto M u atTop) (h : Tendsto ε v (nhds 0)) (p₀ : ∀ i,0<ε i)
    (miss : ∀ i,¬Squarefree (X i)) (f : ∀ i,Array u X M (H i) (B i) (p i))
    (e : ∀ᶠ i in v,At u X M (H i) (B i) (p i) (a i) (q i) (r i))
    (g : ∀ᶠ i in v,Data u M (a i) (q i) (r i) (y i))
    (n : ∀ᶠ i in v,s i≠0) (o : ∀ᶠ i in v,square u (a i) (q i) (r i) (y i))
    (m : ∀ᶠ i in v,Motion (G i) (D i) (s i) (a i) (q i) (r i) (y i))
    (c : ∀ᶠ i in v,Control M (ε i) (G i) (D i))
    (b : ∀ᶠ i in v,Low u M (ε i) (s i)) :
    ∃ C : ℝ,∀ᶠ i in v,Response M C (ε i) (G i) (D i) (s i) := by
  have t := SigmaEcho.top v l p₀
  have w := motion m
  have i := below (tends v l) t (negligible l h)
  have d := Operates.of_motion w (action_add v D) (action_mul v D)
    (fun _ a z => controlled t c a z)
  have z : combine v u s∈small t :=
    (within t).mpr ⟨1,by simpa only [one_mul,Low] using b⟩
  have x := collect f v
  refine common t p₀ (x.signal miss ?_ (data g) (neq.mpr n) (mix o) w
    (F:=family v G ⊓ small t) (inf_le_right.trans i) inf_le_left ⟨w.ms,z⟩ d)
  apply often.mpr
  simpa only [At,joined] using e

#print axioms varying
end
end SigmaMyrtle

/-! The same correction bound applies to all sampled triples on the given orbit and scale. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q r y b : ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : Derivation ℚ (U u) (U u)} {G : Subfield (U u)}
variable {s : U u} {ε C : ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology
open SigmaQuota (Cells Row Wins slope monomial line)
variable {E L : IntermediateField ℚ (U u)}

theorem uniform (l : Tendsto M u atTop) (miss : ∀ i,¬Squarefree (X i)) :
    ∃ C : ℝ,1≤ C ∧ ∀ (ε : ℝ) (_ : 0<ε) (_ : C*ε<2) (H B p a q r y : ℕ → ℕ)
      (G : Subfield (U u)) (D : Derivation ℚ (U u) (U u)) (s : U u),
      Array u X M H B p → At u X M H B p a q r →
      Data u M a q r y → s≠0 → square u a q r y →
      Motion G D s a q r y → Control M ε G D → Low u M ε s →
      Response M C ε G D s := by
  by_contra! h
  choose ε z k H B p a q r y G D s f e g n o m c b j using
    fun i : ℕ => h ((i:ℝ)+1) (by simp)
  obtain ⟨C,hC⟩ := varying l (dwindles z k) z miss f (.of_forall e)
    (.of_forall g) (.of_forall n) (.of_forall o) (.of_forall m)
    (.of_forall c) (.of_forall b)
  obtain ⟨t,ht⟩ := exists_nat_gt C
  have w : ∀ᶠ i in hyperfilter ℕ,t≤ i := Nat.hyperfilter_le_atTop (eventually_ge_atTop t)
  obtain ⟨i,v,x⟩ := (w.and hC).exists
  exact j i (x.mono (ht.le.trans ((Nat.cast_le.mpr v).trans
    (le_add_of_nonneg_right zero_le_one))) (z i).le)

#print axioms uniform
end
end SigmaMyrtle

/-! Every sampled cell either gives a proportional gain or both prime rates have short representatives. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q r y b : ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : Derivation ℚ (U u) (U u)} {G : Subfield (U u)}
variable {s : U u} {ε C : ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology
open SigmaQuota (Cells Row Wins slope monomial line)
variable {E L : IntermediateField ℚ (U u)}

theorem alternative (l : Tendsto M u atTop) (miss : ∀ i,¬Squarefree (X i)) :
    ∃ C : ℝ,1≤ C ∧ ∀ (ε : ℝ) (_ : 0<ε) (_ : ε<1) (_ : C*ε<2)
      (H B p a q r y b : ℕ → ℕ) (L : IntermediateField ℚ (U u)) (D : Derivation ℚ (U u) (U u)),
      Array u X M H B p → At u X M H B p a q r →
      Cells u M a q r y b → Row L D a q r → (∀ z∈L,D z∈L) →
      slope D r≠0 → 1+slope D r≠0 →
      Wins M L D ε ∨ Response M C ε L.toSubfield D (slope D r) := by
  obtain ⟨C,h,u₀⟩ := uniform l miss
  refine ⟨C,h,?_⟩
  intro ε z e j H B p a q r y b L D t k c w f n o
  by_cases v : Wins M L D ε
  · exact .inl v
  right
  have g := c.check l
  have m := w.critical g l f o e v
  refine u₀ ε z j _ _ _ _ _ _ _ _ _ _ t k g.toData n ?_ m (w.control v z.le) (w.slope_low v)
  unfold square
  rw [g.eq,mul_div_cancel_right₀ _ (pow_ne_zero _ (show N u y≠0 from SigmaPlace.prime_nz g.py))]
  exact SigmaPlace.nat_place ..

#print axioms alternative
end
end SigmaMyrtle

/-! A short logarithmic correction generates the extension and removes the prime power from the moving line. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q r y b : ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : Derivation ℚ (U u) (U u)} {G : Subfield (U u)}
variable {s : U u} {ε C : ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology
open SigmaQuota (Cells Row Wins slope monomial line)
variable {E L : IntermediateField ℚ (U u)}
variable {x₁ y₁ : U u} {d : ℤ}
open SigmaQuota (stable moves exchange)
open SigmaRank (ld)
open SigmaContact (source)

def Represents (M : ℕ → ℕ) (C ε : ℝ) (E L : IntermediateField ℚ (U u)) (z : U u) (d : ℤ) :=
  ∃ f : U u,f≠0 ∧ f∉E.acl ∧ line E f=L ∧ z^d/f∈E.acl ∧
    ∀ᶠ i in u,height (f.rep i)≤ C*(ε*rate M i)

lemma represent (h : Row (line E (N u q)) D a q r) (f : ∀ t∈E,D t=0)
    (n : d≠0) (k : x₁≠0) (j : x₁∈line E (N u q)) (v : ld D x₁≠0)
    (z : Adjust M C ε (line E (N u q)).toSubfield D ((d:U u)*ld D x₁)) :
    Represents M C ε E (line E (N u q)) x₁ d := by
  obtain ⟨w,g,e,p,b⟩ := z
  have r₀ := moves f (p.trans_ne (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr n) v) e))
  refine ⟨w,e,r₀,exchange g r₀,?_,b⟩
  apply SigmaPitch.descent D f (h.norm.trans_ne h.qnz) (div_mem (zpow_mem j _) g)
  have m : ld D w=(d:U u)*ld D x₁ := (div_eq_iff e).mpr p
  have o : ld D (x₁^d/w)=0 := by
    rw [SigmaRank.ld_div D e (zpow_ne_zero _ k),SigmaPitch.integer_power D k,m,sub_self]
  exact (div_eq_zero_iff.mp o).resolve_right (div_ne_zero (zpow_ne_zero _ k) e)

#print axioms Represents
#print axioms represent
end
end SigmaMyrtle

/-! The correction for the simple prime is the inverse square of the other two corrections multiplied together. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q r y b : ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : Derivation ℚ (U u) (U u)} {G : Subfield (U u)}
variable {s : U u} {ε C : ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology
open SigmaQuota (Cells Row Wins slope monomial line)
variable {E L : IntermediateField ℚ (U u)}
variable {x₁ y₁ : U u} {d : ℤ}
open SigmaQuota (stable moves exchange)
open SigmaRank (ld)
open SigmaContact (source)

lemma cofactor (i : Adjust M C ε G D (d:U u)) (j : Adjust M C ε G D ((d:U u)*s)) :
    Adjust M (4*C) ε G D ((d:U u)*(-2*(1+s))) := by
  obtain ⟨f,v,z,a,h⟩ := i
  obtain ⟨g,w,n,b,k⟩ := j
  have u₀ := mul_ne_zero z n
  have t : ld D f=(d:U u) := (div_eq_iff z).mpr a
  have r : ld D g=(d:U u)*s := (div_eq_iff n).mpr b
  refine ⟨(f*g)^(-2:ℤ),zpow_mem (mul_mem v w) _,zpow_ne_zero _ u₀,?_,?_⟩
  · apply (div_eq_iff (zpow_ne_zero _ u₀)).mp
    change ld D _=_
    rw [SigmaPitch.integer_power D u₀,SigmaRank.ld_mul D n z,t,r]
    push_cast
    ring
  have e := eventually_rep_mk u (((f.rep*g.rep)^2)⁻¹)
  rw [mk_inv,map_pow,map_mul,mk_rep,mk_rep] at e
  filter_upwards [h,k,e] with i p q x
  rw [zpow_neg,zpow_ofNat,x,Pi.inv_apply,Pi.pow_apply,Pi.mul_apply,height_inv,pow_two]
  have y := height_mul_le (f.rep i) (g.rep i)
  have l₀ := height_mul_le (f.rep i*g.rep i) (f.rep i*g.rep i)
  linarith

#print axioms cofactor
end
end SigmaMyrtle

/-! All three powers return to the preceding field after multiplication by short factors. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q r y b : ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : Derivation ℚ (U u) (U u)} {G : Subfield (U u)}
variable {s : U u} {ε C : ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology
open SigmaQuota (Cells Row Wins slope monomial line)
variable {E L : IntermediateField ℚ (U u)}
variable {x₁ y₁ : U u} {d : ℤ}
open SigmaQuota (stable moves exchange)
open SigmaRank (ld)
open SigmaContact (source)

def Recovery (M : ℕ → ℕ) (C ε : ℝ) (E : IntermediateField ℚ (U u)) (a q r : ℕ → ℕ) :=
  ∃ d : ℤ,d≠0 ∧ d.natAbs≤93312 ∧
    Represents M C ε E (line E (N u q)) (N u q) d ∧
    Represents M C ε E (line E (N u q)) (N u r) d ∧
    Represents M (4*C) ε E (line E (N u q)) (N u a) d

lemma recover (h : Row (line E (N u q)) D a q r) (f : ∀ t∈E,D t=0)
    (j : slope D r≠0) (k : 1+slope D r≠0)
    (z : Response M C ε (line E (N u q)).toSubfield D (slope D r)) :
    Recovery M C ε E a q r := by
  obtain ⟨d,n,b,x,y⟩ := z
  have v : ld D (N u a) = -2*(1+slope D r) := (div_eq_iff h.anz).mpr h.motion
  refine ⟨d,n,b, represent h f n h.qnz h.mq (h.normed.trans_ne one_ne_zero) ?_,
    represent h f n h.rnz h.mr j y,represent h f n h.anz h.ma ?_ ?_⟩
  · rwa [h.normed,mul_one]
  · rw [v]
    exact mul_ne_zero (by norm_num) k
  rw [v]
  exact cofactor x y

#print axioms Recovery
#print axioms recover
end
end SigmaMyrtle

/-! Uniform gain or simultaneous short representatives for all three inputs of a fresh split. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q r y b : ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : Derivation ℚ (U u) (U u)} {G : Subfield (U u)}
variable {s : U u} {ε C : ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology
open SigmaQuota (Cells Row Wins slope monomial line)
variable {E L : IntermediateField ℚ (U u)}
variable {x₁ y₁ : U u} {d : ℤ}
open SigmaQuota (stable moves exchange)
open SigmaRank (ld)
open SigmaContact (source)

theorem dichotomy (l : Tendsto M u atTop) (miss : ∀ i,¬Squarefree (X i)) :
    ∃ C : ℝ,1≤ C ∧ ∀ (ε : ℝ) (_ : 0<ε) (_ : ε<1) (_ : C*ε<2)
      (H B p a q r y b : ℕ → ℕ) (E : IntermediateField ℚ (U u)) (D : Derivation ℚ (U u) (U u)),
      Array u X M H B p → At u X M H B p a q r →
      Cells u M a q r y b → SigmaFerry.Fresh E a q r →
      (∀ z∈E,D z=0) → D (N u q)=N u q →
      Wins M (line E (N u q)) D ε ∨ Recovery M C ε E a q r := by
  obtain ⟨C,c,t⟩ := alternative l miss
  refine ⟨C,c,?_⟩
  intro ε z e j H B p a q r y b E D v i w h f g
  have k := (SigmaFerry.step w l).row h f g
  obtain ⟨s,n⟩ := SigmaFerry.direction k f h.fr h.fa
  exact (t ε z e j _ _ _ _ _ _ _ _ _ _ v i w k (fun _ u => stable f g u) s n).imp_right
    (recover k f s n)

#print axioms dichotomy
end
end SigmaMyrtle

/-! Above the height threshold the primes themselves are admissible corrections. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q r y b : ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : Derivation ℚ (U u) (U u)} {G : Subfield (U u)}
variable {s : U u} {ε C : ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology
open SigmaQuota (Cells Row Wins slope monomial line)
variable {E L : IntermediateField ℚ (U u)}
variable {x₁ y₁ : U u} {d : ℤ}
open SigmaQuota (stable moves exchange)
open SigmaRank (ld)
open SigmaContact (source)
open SigmaFerry (Fresh)
open SigmaReef (Credit)
open SigmaQuota (Earns Window)
open SigmaEcho (band)

lemma self (g : ∀ᶠ i in u,(q i).Prime) (w : band u M q)
    (e : N u q∉E.acl) (z : line E (N u q)=L) (k : 2≤ C*ε) :
    Represents M C ε E L (N u q) 1 := by
  have m : N u q≠0 := SigmaPlace.prime_nz g
  refine ⟨N u q,m,e,z,?_,?_⟩
  · rw [zpow_one,div_self m];exact one_mem _
  filter_upwards [g,w,eventually_rep_mk u (fun i => (q i:ℚ))] with i p b a
  rw [show (N u q).rep i=(q i:ℚ) from a,log_nat p.ne_zero,←mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_right ((by norm_num : (1001/1000:ℝ)≤2).trans k)
    (Real.log_natCast_nonneg _))

lemma ceiling (h : Row (line E (N u q)) D a q r) (f : Fresh E a q r)
    (w : Window u M a q r y b) (k : 2≤ C*ε) : Recovery M C ε E a q r := by
  refine ⟨1,one_ne_zero,by decide,self w.pq w.bq f.fq rfl k,
    self w.pr w.br f.fr (exchange h.mr f.fr) k,
    self w.pa w.ba f.fa (exchange h.ma f.fa) ?_⟩
  linarith

#print axioms self
#print axioms ceiling
end
end SigmaMyrtle

/-! Only the product of the height multiplier and the gain matters for recovery. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q r y b : ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : Derivation ℚ (U u) (U u)} {G : Subfield (U u)}
variable {s : U u} {ε C : ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology
open SigmaQuota (Cells Row Wins slope monomial line)
variable {E L : IntermediateField ℚ (U u)}
variable {x₁ y₁ : U u} {d : ℤ}
open SigmaQuota (stable moves exchange)
open SigmaRank (ld)
open SigmaContact (source)

lemma Represents.increase {R t : ℝ} (h : Represents M C ε E L x₁ d)
    (e : C*ε≤ R*t) : Represents M R t E L x₁ d := by
  obtain ⟨f,i,j,k,v,g⟩ := h
  refine ⟨f,i,j,k,v,?_⟩
  filter_upwards [g] with n w
  apply w.trans
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right e (Real.log_natCast_nonneg _)

lemma Recovery.increase {R t : ℝ} (h : Recovery M C ε E a q r) (e : C*ε≤ R*t) :
    Recovery M R t E a q r := by
  obtain ⟨d,i,j,f,g,b⟩ := h
  exact ⟨d,i,j,f.increase e,g.increase e,b.increase (by linarith)⟩

#print axioms Represents.increase
#print axioms Recovery.increase
end
end SigmaMyrtle

/-! Match the height losses to a positive contribution to the simultaneous Jacobian bound. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q r y b : ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : Derivation ℚ (U u) (U u)} {G : Subfield (U u)}
variable {s : U u} {ε C : ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology
open SigmaQuota (Cells Row Wins slope monomial line)
variable {E L : IntermediateField ℚ (U u)}
variable {x₁ y₁ : U u} {d : ℤ}
open SigmaQuota (stable moves exchange)
open SigmaRank (ld)
open SigmaContact (source)
open SigmaFerry (Fresh)
open SigmaReef (Credit)
open SigmaQuota (Earns Window)
open SigmaEcho (band)

theorem priced (l : Tendsto M u atTop) (miss : ∀ i,¬Squarefree (X i)) :
    ∃ R : ℝ,1≤ R ∧ ∀ (H B p a q r y b : ℕ → ℕ) (E : IntermediateField ℚ (U u)),
      Array u X M H B p → At u X M H B p a q r →
      Cells u M a q r y b → Fresh E a q r → (Base l : Set (U u))⊆E →
      ∃ t : ℝ,0< t ∧ Credit l E (N u q) t ∧ Recovery M R t E a q r := by
  obtain ⟨C,c,alt⟩ := dichotomy l miss
  let K := max C 2
  have k : 2≤ K := le_max_right ..
  refine ⟨2*K,by linarith,?_⟩
  intro H B p a q r y b E v i w h base
  obtain ⟨D,f,d⟩ := h.normalize
  have m := SigmaFerry.step w l
  have j := m.row h f d
  obtain ⟨δ,b₀,z⟩ := m.positive l h j f base
  have big : ∀ t,1≤ t → Recovery M K t E a q r :=
    fun t ht => ceiling j h (w.check l) (k.trans (le_mul_of_one_le_right (by linarith) ht))
  have small (t : ℝ) (p₀ : 0< t) (e : t<1) :
      Earns M (line E (N u q)) D t ∨ Recovery M K t E a q r := by
    rcases lt_or_ge (C*t) 2 with a₀|a₀
    · exact (alt _ p₀ e a₀ _ _ _ _ _ _ _ _ _ _ v i w h f d).imp Wins.earns
        (fun r₀ => r₀.increase (mul_le_mul_of_nonneg_right (le_max_left ..) p₀.le))
    exact .inr (ceiling j h (w.check l) (a₀.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) p₀.le)))
  obtain ⟨t,_,u₀,q₀⟩ := SigmaQuota.grid (j.zero M) big small b₀
  have pay : Earns M (line E (N u q)) D (max t δ) := by
    rcases le_total t δ with r|r
    · rw [max_eq_right r];exact z.earns
    rwa [max_eq_left r]
  have b₁ := b₀.trans_le (le_max_right t δ)
  refine ⟨max t δ,b₁,⟨m.short l,j.qnz,b₁.le,D,f,d,pay⟩,q₀.increase ?_⟩
  rw [show 2*K*max t δ=K*(max t δ+max t δ) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left ..) (le_max_right ..)) (by linarith)

#print axioms priced
end
end SigmaMyrtle

/-! All paid contributions in an arbitrary well order fit within the initial cost. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I : Type} [LinearOrder I] [WellFoundedLT I] {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q r y b : ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : Derivation ℚ (U u) (U u)} {G : Subfield (U u)}
variable {s : U u} {ε C : ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology
open SigmaQuota (Cells Row Wins slope monomial line)
variable {E L : IntermediateField ℚ (U u)}
variable {x₁ y₁ : U u} {d : ℤ}
open SigmaQuota (stable moves exchange)
open SigmaRank (ld)
open SigmaContact (source)
open SigmaFerry (Fresh)
open SigmaReef (Credit)
open SigmaQuota (Earns Window)
open SigmaEcho (band)
open SigmaSequence (desk Fuel)
open SigmaQuota (primes)
variable {S : Set (U u)} {β : ℝ} {Q R A₀ Y B₀ : I → ℕ → ℕ} {t : I → ℝ}

lemma sum_credit (g : Fuel l S β) {z : I → U u}
    (h : ∀ i,Credit l (desk S z i) (z i) (t i)) :
    Summable t ∧ ∀ s : Finset I,∑ i∈s,t i≤β := by
  choose D b n a using fun i => (h i).2.2.2
  choose f m nz k r using a
  have w : SigmaFort.Track l S z D t f :=
    ⟨fun i => (h i).1,fun i => (h i).2.1,b,n,fun i => (h i).2.2.1,m,nz,k,r⟩
  exact ⟨w.summable g,w.bound g⟩

#print axioms sum_credit
end
end SigmaMyrtle

/-! A single summable sequence controls all three input powers at each fresh sampled split. -/

namespace SigmaMyrtle
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I : Type} [LinearOrder I] [WellFoundedLT I] {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X H B p a q r y b : ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : Derivation ℚ (U u) (U u)} {G : Subfield (U u)}
variable {s : U u} {ε C : ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology
open SigmaQuota (Cells Row Wins slope monomial line)
variable {E L : IntermediateField ℚ (U u)}
variable {x₁ y₁ : U u} {d : ℤ}
open SigmaQuota (stable moves exchange)
open SigmaRank (ld)
open SigmaContact (source)
open SigmaFerry (Fresh)
open SigmaReef (Credit)
open SigmaQuota (Earns Window)
open SigmaEcho (band)
open SigmaSequence (desk Fuel)
open SigmaQuota (primes)
variable {S : Set (U u)} {β : ℝ} {Q R A₀ Y B₀ : I → ℕ → ℕ} {t : I → ℝ}

def Starts (u : Ultrafilter ℕ) (X M a q r : ℕ → ℕ) :=
  ∃ H B p,Array u X M H B p ∧ At u X M H B p a q r

theorem simultaneous (miss : ∀ i,¬Squarefree (X i)) (g : Fuel l S β) (z : (Base l : Set (U u))⊆S)
    (h : ∀ i,Starts u X M (A₀ i) (Q i) (R i))
    (c : ∀ i,Cells u M (A₀ i) (Q i) (R i) (Y i) (B₀ i))
    (f : ∀ i,Fresh (desk S (primes u Q) i) (A₀ i) (Q i) (R i)) :
    ∃ (C : ℝ) (t : I → ℝ),1≤ C ∧ (∀ i,0< t i) ∧ Summable t ∧
      (∀ s : Finset I,∑ i∈s,t i≤β) ∧
      ∀ i,Recovery M C (t i) (desk S (primes u Q) i) (A₀ i) (Q i) (R i) := by
  obtain ⟨C,k,w⟩ := priced l miss
  choose H B p v b using h
  choose r e m a using fun i => w _ _ _ _ _ _ _ _ _ (v i) (b i) (c i) (f i)
    (fun _ t => subset_adjoin ℚ _ (.inl (z t)))
  have j := sum_credit (z:=primes u Q) g m
  exact ⟨C,r,k,e,j.1,j.2,a⟩

#print axioms Starts
#print axioms simultaneous
end
end SigmaMyrtle
