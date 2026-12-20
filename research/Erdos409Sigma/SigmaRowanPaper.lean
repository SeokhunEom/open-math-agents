import SigmaHazelListPaper
import SigmaOakPaper
import SigmaCofactorTriple

/-! Uniform hitting for small cofactor to base ratios, with no hypothesis on plane equations. -/

/-! A small cofactor to base ratio at each of three observations gives a common gain regardless of the two selected times. -/

namespace SigmaRowan
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain)
open SigmaLookup (lookup on_label)
open SigmaLabels (exactField)
open SigmaCopies (sampleMap)
open MvPolynomial
variable {I J : Type} {u : Ultrafilter ℕ} {N τ : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : Subfield (U u)} {x : J → ℕ → ℚ}
variable {F : Filter ℕ}
open SigmaChord (view)
open SigmaCedar (Paths start)
open SigmaGenericPair (variableAt)
open SigmaTables (constants)
open SigmaLookup (Small)
variable {a q : ℕ → ℕ} {m r i j : ℕ}
open SigmaLime (Index Tables move raw Rule Label Realizes relates classify all_shifts read sequence exactAt)
variable {d D h : ℕ}
open SigmaTables (Broad)
open SigmaChord (shift)
open SigmaSaving (initial chain_run)
open SigmaCedar (Row)
open SigmaPine (Bound late late_view State late_paths link Rich)
open SigmaHazel (Ratio)
open SigmaSieve (Chain)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCofactor (Marked RareList)
variable {k t : ℕ} {A Q : ℕ → ℕ → ℕ}

lemma Ratio.size {k n a q : ℕ} (e : Ratio k n a q) :
    (a*q^2)^k ≤ n^(k-1)*(q^k)^3 := by
  rw [mul_pow,pow_right_comm q 2 k]
  apply (Nat.mul_le_mul_right _ e).trans
  exact le_of_eq (by ring)

lemma profit {y z x n q : ℕ} (w : 0< k) (x₀ : x^k≤ n^(k-1)*(q^k)^3)
    (y₀ : x^k≤ n^(k-1)*(y^k)^3) (z₀ : x^k≤ n^(k-1)*(z^k)^3) :
    x^k*n ≤ (n*q*(y*z))^k := by
  apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ)≠0)).mp
  calc
    _ = x^k*x^k*x^k*n^3 := by ring
    _ ≤ n^(k-1)*(q^k)^3*(n^(k-1)*(y^k)^3)*(n^(k-1)*(z^k)^3)*n^3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul x₀ y₀) z₀)
    _ = ((n^(k-1)*n)*q^k*(y^k*z^k))^3 := by ring
    _ = _ := by rw [←pow_succ,Nat.sub_add_cancel w,mul_pow (n*q),mul_pow n,mul_pow y]

#print axioms Ratio.size
#print axioms profit
end
end SigmaRowan

/-! An arbitrary pair of selected steps satisfies the uniform row estimate even with gaps. -/

namespace SigmaRowan
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain)
open SigmaLookup (lookup on_label)
open SigmaLabels (exactField)
open SigmaCopies (sampleMap)
open MvPolynomial
variable {I J : Type} {u : Ultrafilter ℕ} {N τ : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : Subfield (U u)} {x : J → ℕ → ℚ}
variable {F : Filter ℕ}
open SigmaChord (view)
open SigmaCedar (Paths start)
open SigmaGenericPair (variableAt)
open SigmaTables (constants)
open SigmaLookup (Small)
variable {a q : ℕ → ℕ} {m r i j : ℕ}
open SigmaLime (Index Tables move raw Rule Label Realizes relates classify all_shifts read sequence exactAt)
variable {d D h : ℕ}
open SigmaTables (Broad)
open SigmaChord (shift)
open SigmaSaving (initial chain_run)
open SigmaCedar (Row)
open SigmaPine (Bound late late_view State late_paths link Rich)
open SigmaHazel (Ratio)
open SigmaSieve (Chain)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCofactor (Marked RareList)
variable {k t : ℕ} {A Q : ℕ → ℕ → ℕ}

lemma as_run {N m : ℕ} {a q : ℕ → ℕ} (e : Chain N m a q) :
    SigmaTurning.Run N m q a := by
  refine ⟨?_,e.2⟩
  intro i j
  obtain ⟨a,q,_,_,_,na,nq,w⟩ := e.1 i j
  exact ⟨q,a,nq,na,w⟩

def SmallRatios (u : Ultrafilter ℕ) (N : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) (k : ℕ) :=
  ∀ i,∀ᶠ n in u,Ratio k (N n) (A n i) (Q n i)

lemma rows (w : Paths u N Q A) (e : SmallRatios u N A Q k) (p : 0< k)
    (h : Fin 2 → ℕ) : ∀ᶠ n in u,Row h k (N n) (Q n) (A n) := by
  filter_upwards [w.top.eventually (eventually_ge_atTop 256),w.run (univ.sup h+1),
    e 0,e (h 0+1),e (h 1+1)] with n t y x₀ x₁ x₂
  have v := chain_run (Nat.succ_pos _) t y
  have hi (j : Fin 2) := Nat.lt_succ_of_le (le_sup (f:=h) (mem_univ j))
  have i (j : Fin 2) : A n 0*Q n 0^2 ≤ A n (h j+1)*Q n (h j+1)^2 :=
    ((as_run y).grows (Nat.succ_pos _) (hi j)).le
  refine ⟨v.init,fun j => v.row (h j) (hi j),?_⟩
  rw [Fin.prod_univ_two]
  exact profit p (Ratio.size x₀) ((Nat.pow_le_pow_left (i 0) _).trans (Ratio.size x₁))
    ((Nat.pow_le_pow_left (i 1) _).trans (Ratio.size x₂))

#print axioms as_run
#print axioms SmallRatios
#print axioms rows
end
end SigmaRowan

/-! Every finite block has transcendence degree at most two over exact level coefficients. -/

namespace SigmaRowan
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain)
open SigmaLookup (lookup on_label)
open SigmaLabels (exactField)
open SigmaCopies (sampleMap)
open MvPolynomial
variable {I J : Type} {u : Ultrafilter ℕ} {N τ : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : Subfield (U u)} {x : J → ℕ → ℚ}
variable {F : Filter ℕ}
open SigmaChord (view)
open SigmaCedar (Paths start)
open SigmaGenericPair (variableAt)
open SigmaTables (constants)
open SigmaLookup (Small)
variable {a q : ℕ → ℕ} {m r i j : ℕ}
open SigmaLime (Index Tables move raw Rule Label Realizes relates classify all_shifts read sequence exactAt)
variable {d D h : ℕ}
open SigmaTables (Broad)
open SigmaChord (shift)
open SigmaSaving (initial chain_run)
open SigmaCedar (Row)
open SigmaPine (Bound late late_view State late_paths link Rich)
open SigmaHazel (Ratio)
open SigmaSieve (Chain)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCofactor (Marked RareList)
variable {k t : ℕ} {A Q : ℕ → ℕ → ℕ}

lemma bound (w : Paths u N (view τ q) (view τ a))
    (e : SmallRatios u N (view τ a) (view τ q) k)
    (p : 0< k) (b : Broad u N (State τ a q 0)) : Bound u N τ a q 2 := by
  intro r s y
  have t : Small u N plain plain := SigmaLookup.table u N plain (fun _ _ => ())
  let g : Fin (2+1) ≃ Option (Fin 2) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine SigmaMaple.rank (r:=r) w b t (by decide : 0<2) p (fun h _ _ => rows w e p h) _
    ?_ (y.comp g g.injective)
  intro i
  apply IntermediateField.le_acl
  apply IntermediateField.subset_adjoin
  change liftQ u (raw r τ a q (s (g i)))∈_
  rcases s (g i) with ⟨l,_|_⟩
  · exact .inl ⟨l.val,l.isLt,rfl⟩
  exact .inr ⟨l.val,l.isLt,rfl⟩

lemma multiple (w : SmallRatios u N A Q k) (h : ℕ) :
    ∀ᶠ n in u,∀ i≤ h, Ratio k (N n) (A n i) (Q n i) := by
  have t := eventually_all.mpr (fun j : Fin (h+1) => w j.val)
  filter_upwards [t] with n v
  exact fun i r => v ⟨i,by omega⟩

#print axioms bound
#print axioms multiple
end
end SigmaRowan

/-! Rank below two in a three-row window puts all three pairs on small lists of plane curves. -/

namespace SigmaRowan
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain)
open SigmaLookup (lookup on_label)
open SigmaLabels (exactField)
open SigmaCopies (sampleMap)
open MvPolynomial
variable {I J : Type} {u : Ultrafilter ℕ} {N τ : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : Subfield (U u)} {x : J → ℕ → ℚ}
variable {F : Filter ℕ}
open SigmaChord (view)
open SigmaCedar (Paths start)
open SigmaGenericPair (variableAt)
open SigmaTables (constants)
open SigmaLookup (Small)
variable {a q : ℕ → ℕ} {m r i j : ℕ}
open SigmaLime (Index Tables move raw Rule Label Realizes relates classify all_shifts read sequence exactAt)
variable {d D h : ℕ}
open SigmaTables (Broad)
open SigmaChord (shift)
open SigmaSaving (initial chain_run)
open SigmaCedar (Row)
open SigmaPine (Bound late late_view State late_paths link Rich)
open SigmaHazel (Ratio)
open SigmaSieve (Chain)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCofactor (Marked RareList)
variable {k t : ℕ} {A Q : ℕ → ℕ → ℕ}

lemma mark (l : Tendsto N u atTop) (x : ¬AlgebraicIndependent (Tables l) (pair u a q))
    (m : ℕ) : Marked u N q a m := by
  have g : ¬SigmaCofactor.Away u N q a m := by
    intro h
    apply x
    apply SigmaCofactor.flipped (SigmaCofactor.generic l h) plain
    refine ⟨fun _ => {()},?_,by simp⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa using hn
  unfold SigmaCofactor.Away at g
  push Not at g
  obtain ⟨n,D,h,t,f⟩ := g
  exact ⟨n,D,h,t,f⟩

lemma triple (l : Tendsto N u atTop) (x : ¬Rich 2 l τ a q 3 i) (m : ℕ) :
    ∀ j≤2,Marked u N (atIndex (view τ (late τ q i)) j)
      (atIndex (view τ (late τ a i)) j) m := by
  intro j b
  refine mark l (fun z => x ?_) m
  let g : Fin 2 ≃ Bool := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun t => (⟨j,by omega⟩,g t),?_⟩
  convert! z.comp g g.injective using 1
  funext t
  simp only [Function.comp_apply,read]
  cases g t <;> apply congrArg (liftQ u) <;> funext n <;>
    simp only [SigmaLime.pair, ite_true,Bool.false_eq_true,ite_false,
      SigmaLime.sequence,atIndex,late_view,shift]

#print axioms mark
#print axioms triple
end
end SigmaRowan

/-! A broad sample cannot realize the three marked rows in the ratio regime. -/

namespace SigmaRowan
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain)
open SigmaLookup (lookup on_label)
open SigmaLabels (exactField)
open SigmaCopies (sampleMap)
open MvPolynomial
variable {I J : Type} {u : Ultrafilter ℕ} {N τ : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : Subfield (U u)} {x : J → ℕ → ℚ}
variable {F : Filter ℕ}
open SigmaChord (view)
open SigmaCedar (Paths start)
open SigmaGenericPair (variableAt)
open SigmaTables (constants)
open SigmaLookup (Small)
variable {a q : ℕ → ℕ} {m r i j : ℕ}
open SigmaLime (Index Tables move raw Rule Label Realizes relates classify all_shifts read sequence exactAt)
variable {d D h : ℕ}
open SigmaTables (Broad)
open SigmaChord (shift)
open SigmaSaving (initial chain_run)
open SigmaCedar (Row)
open SigmaPine (Bound late late_view State late_paths link Rich)
open SigmaHazel (Ratio)
open SigmaSieve (Chain)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCofactor (Marked RareList)
variable {k t : ℕ} {A Q : ℕ → ℕ → ℕ}

lemma avoid (w : Paths u N Q A) (p : 3≤ k) (e : SmallRatios u N A Q k)
    (b : ∀ j≤2,Broad u N (SigmaCofactor.start Q A j))
    (m : ∀ j≤2,Marked u N (atIndex Q j) (atIndex A j) ((96*k)*2)) : False := by
  obtain ⟨n,D,t,f,g⟩ := SigmaCofactor.triple_list m
  obtain ⟨L,v⟩ := eventually_atTop.mp ((SigmaHazel.ratio_lists k n p).and t)
  choose! J E j a r using
    fun s (l : L≤ s) => (v s l).1 (D s) (v s l).2 (f s)
  have h : ∀ᶠ s in atTop,(J s).card^48≤ s^47 := eventually_atTop.mpr ⟨L,j⟩
  have z : ∀ᶠ s in atTop,(E s).card^(8*k-1+1)≤ s^(8*k-1) := by
    rw [show 8*k-1+1=8*k by omega]
    exact eventually_atTop.mpr ⟨L,a⟩
  have u₀ := eventually_all.mpr (fun i : Fin 3 =>
    (b i (by omega) 47 _ h).and (b i (by omega) _ _ z))
  obtain ⟨i,o,y,c,l,d⟩ :=
    (g.and ((w.top.eventually (eventually_ge_atTop L)).and
      ((w.run 5).and ((multiple e 4).and u₀)))).exists
  have s : SigmaAtlas.Residues (Q i) :=
    ⟨(c.1 1 (by decide)).2.2.2.2.1,(c.1 2 (by decide)).2.2.2.2.1⟩
  obtain ⟨q,t₀,y₀⟩ := r _ y _ _ (as_run c) s o l
  exact y₀.elim (d ⟨q,by omega⟩).1 (d ⟨q,by omega⟩).2

#print axioms avoid
end
end SigmaRowan

/-! Three-row avoidance contradicts the rank drop on every stable family with small ratios throughout. -/

namespace SigmaRowan
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain)
open SigmaLookup (lookup on_label)
open SigmaLabels (exactField)
open SigmaCopies (sampleMap)
open MvPolynomial
variable {I J : Type} {u : Ultrafilter ℕ} {N τ : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : Subfield (U u)} {x : J → ℕ → ℚ}
variable {F : Filter ℕ}
open SigmaChord (view)
open SigmaCedar (Paths start)
open SigmaGenericPair (variableAt)
open SigmaTables (constants)
open SigmaLookup (Small)
variable {a q : ℕ → ℕ} {m r i j : ℕ}
open SigmaLime (Index Tables move raw Rule Label Realizes relates classify all_shifts read sequence exactAt)
variable {d D h : ℕ}
open SigmaTables (Broad)
open SigmaChord (shift)
open SigmaSaving (initial chain_run)
open SigmaCedar (Row)
open SigmaPine (Bound late late_view State late_paths link Rich)
open SigmaHazel (Ratio)
open SigmaSieve (Chain)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCofactor (Marked RareList)
variable {k t : ℕ} {A Q : ℕ → ℕ → ℕ}

structure Source (u : Ultrafilter ℕ) (N τ a q : ℕ → ℕ) (k : ℕ) : Prop where
  paths : Paths u N (view τ q) (view τ a)
  broad : ∀ i,Broad u N (State τ a q i)
  sizes : SmallRatios u N (view τ a) (view τ q) k

lemma Source.rich (b : Source u N τ a q k) (p : 3≤ k) (i : ℕ) :
    Rich 2 b.paths.top τ a q 3 i := by
  by_contra x
  refine avoid (late_paths b.paths i) p ?_ ?_ (triple b.paths.top x _)
  · intro j
    filter_upwards [b.sizes (i+j)] with n h
    rw [late_view,late_view]
    exact h
  intro j _
  refine (b.broad (i+j)).map (fun z : ℕ × ℕ => z.2*z.1^2) (.of_forall fun n => ?_)
  rw [State,SigmaCofactor.start,late_view,late_view]
  rfl

theorem impossible (b : SigmaChord.Stable τ F) (c : ∀ n,N (τ n)=N n) (p : 3≤ k)
    (e : ∀ u : Ultrafilter ℕ,(u : Filter ℕ)≤ F → Source u N τ a q k) : False := by
  have h (u : Ultrafilter ℕ) (z : (u : Filter ℕ)≤ F) : Bound u N τ a q 2 :=
    bound (e u z).paths (e u z).sizes (by omega) ((e u z).broad 0)
  obtain ⟨u,w,i,t⟩ := SigmaPine.drop b c h (fun u z => (e u z).paths) 3
  exact t ((e u w).rich p i)

#print axioms Source
#print axioms Source.rich
#print axioms impossible
end
end SigmaRowan

/-! Enumerate avoided families under an arbitrary condition on the prime chain. -/

namespace SigmaRowan
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHazel (Ratio)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}

structure Miss (P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop) (n L : ℕ) (E : Finset ℕ) (a q : ℕ → ℕ) : Prop where
  chain : Chain n L a q
  test : P n L a q
  skip : ∀ i,i< L → a i*q i^2 ∉ E

def Represents (P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop) (N B : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) :=
  ∀ (n L : ℕ) (E : Finset ℕ),(∃ a q,Miss P n L E a q) →
    ∃ r,N r=n ∧ B r=L ∧ Miss P n L E (A r) (Q r)

lemma select (P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop) : ∃ N B A Q,Represents P N B A Q := by
  obtain ⟨f,s⟩ := exists_surjective_nat (ℕ × ℕ × Finset ℕ)
  have w (n L : ℕ) (E : Finset ℕ) (p : ∃ a q,Miss P n L E a q) :
      ∃ a q,Miss P n L E a q := p
  choose! a q e using w
  refine ⟨fun r => (f r).1,fun r => (f r).2.1,
    fun r => a (f r).1 (f r).2.1 (f r).2.2,
    fun r => q (f r).1 (f r).2.1 (f r).2.2,?_⟩
  intro n L E p
  obtain ⟨r,g⟩ := s (n,L,E)
  exact ⟨r,by simpa [g] using e n L E p⟩

def Covers (P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop) (h : ℕ) :=
  ∃ L : ℕ,h< L ∧ ∃ E : ℕ → Finset ℕ,RareList E ∧
    ∀ᶠ n in atTop,∀ a q,¬Miss P n L (E n) a q

lemma escape (f : ¬Covers P h) (p : RareList E) (t : ℕ) :
    ∃ n L,t≤ n ∧ t< L ∧ ∃ a q,Miss P n L (E n) a q := by
  by_contra! b
  refine f ⟨h+t+1,by omega,E,p,?_⟩
  filter_upwards [eventually_ge_atTop t] with n y
  exact b n _ y (by omega)

#print axioms Miss
#print axioms Represents
#print axioms select
#print axioms Covers
#print axioms escape
end
end SigmaRowan

/-! Avoidance by arbitrarily long chains defines a forward-stable proper filter. -/

namespace SigmaRowan
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHazel (Ratio)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}

lemma Miss.mono {n : ℕ} {E E' : Finset ℕ}
    (s : Miss P n L E a q) (w : E' ⊆ E) : Miss P n L E' a q :=
  ⟨s.chain,s.test,fun i l r => s.skip i l (w r)⟩

def avoiding (P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop) (N B : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) : Filter ℕ where
  sets := {Z | ∃ (t : ℕ) (E : ℕ → Finset ℕ),RareList E ∧
    ∀ n,t≤ N (level n) → pos n+t< B (level n) →
      Miss P (N (level n)) (B (level n)) (E (N (level n))) (A (level n)) (Q (level n)) → n∈Z}
  univ_sets := ⟨0,_,rare_empty,fun _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro Z Y ⟨t,E,r,b⟩ e
    exact ⟨t,E,r,fun n l p s => e (b n l p s)⟩
  inter_sets := by
    rintro Z Y ⟨t,E,r,s⟩ ⟨j,H,u,g⟩
    obtain ⟨U,l,r₁,r₂⟩ := SigmaSpruce.both r u
    refine ⟨max t j,U,l,?_⟩
    intro n f p z
    exact ⟨s n (by omega) (by omega) (z.mono (r₁ _)),g n (by omega) (by omega) (z.mono (r₂ _))⟩

theorem stable (r : Represents P N B A Q) (f : ¬Covers P h) :
    SigmaChord.Stable advance (avoiding P N B A Q) := by
  constructor
  · rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    rintro ⟨t,E,s,p⟩
    obtain ⟨n,L,b,c,w⟩ := escape f s t
    obtain ⟨j,i,y,z⟩ := r n L (E n) w
    have x : level (Nat.pair j 0)=j := by simp [level]
    exact p (Nat.pair j 0) (by rwa [x,i]) (by simpa [x,y,pos] using c) (by rwa [x,i,y])
  rintro Z ⟨t,E,s,p⟩
  apply Filter.mem_map.mpr
  refine ⟨t+1,E,s,?_⟩
  intro n l e u
  have x : level (advance n)=level n := by simp [advance,level]
  have y : pos (advance n)=pos n+1 := by simp [advance,pos]
  exact p (advance n) (by rw [x];omega) (by rw [x,y];omega) (by rwa [x])

#print axioms Miss.mono
#print axioms avoiding
#print axioms stable
end
end SigmaRowan

/-! Every sufficiently long chain with small ratios meets a single power-saving list of states. -/

namespace SigmaRowan
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHazel (Ratio)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}

def Low (k n L : ℕ) (a q : ℕ → ℕ) :=
  ∀ i< L,Ratio k n (a i) (q i)

theorem source (w : (u : Filter ℕ)≤ avoiding (Low k) N B A Q) :
    Source u (N ∘ level) advance (sample A) (sample Q) k := by
  constructor
  · constructor
    · apply tendsto_atTop.2
      intro t
      exact w ⟨t,_,rare_empty,fun _ s _ _ => s⟩
    intro j
    apply w
    refine ⟨j,_,rare_empty,?_⟩
    intro n _ b t
    change SigmaSieve.Chain _ _ _ _
    rw [read_sample,read_sample]
    exact SigmaKey.cut t.chain (by omega)
  · intro i r E c
    apply w
    refine ⟨i,E,⟨r,c⟩,?_⟩
    intro n _ b t
    change State advance (sample A) (sample Q) i n∉E (N (level n))
    rw [State,read_sample,read_sample]
    exact t.skip (pos n+i) (by omega)
  intro i
  apply w
  refine ⟨i,_,rare_empty,?_⟩
  intro n _ b t
  change Ratio k (N (level n)) (view advance (sample A) n i) (view advance (sample Q) n i)
  rw [read_sample,read_sample]
  exact t.test (pos n+i) b

theorem cover (k : ℕ) (p : 3≤ k) (h : ℕ) : Covers (Low k) h := by
  by_contra f
  obtain ⟨N,B,A,Q,r⟩ := select (Low k)
  exact impossible (stable r f) (by simp [advance,level]) p (fun _ z => source z)

#print axioms Low
#print axioms source
#print axioms cover
end
end SigmaRowan

/-! Pass from states to actual differences and to three consecutive minima. -/

namespace SigmaRowan
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHazel (Ratio)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}

theorem Covers.differences (c₀ : Covers P h) :
    ∃ L d T : ℕ,h< L ∧ 0< d ∧ ∀ N≥ T,∃ S : Finset (ℤ × ℤ),S.card^(d+1)≤ N^d ∧
      ∀ a q,Chain N L a q → P N L a q →
        ∃ i< L,((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i) ∈ S := by
  obtain ⟨L,t,E,⟨d,c⟩,f⟩ := c₀
  obtain ⟨T,r⟩ := eventually_atTop.1 (c.and f)
  refine ⟨L,d+1,max 1 T,t,by omega,fun N n => ?_⟩
  have z := r N (by omega)
  refine ⟨(E N).image SigmaSpruce.difference,?_,?_⟩
  · apply (Nat.pow_le_pow_left card_image_le _).trans
    exact SigmaPrefixList.relax (m:=d+1) (k:=d+1+1) (by omega) (by omega) z.1 (by omega)
  intro a q b y
  by_contra! m
  apply z.2 a q
  refine ⟨b,y,fun i l s => ?_⟩
  exact m i l (mem_image.mpr ⟨_,s,SigmaSpruce.edge b l⟩)


theorem differences (k : ℕ) (p : 3≤ k) (h : ℕ) :
    ∃ L d T : ℕ,h< L ∧ 0< d ∧ ∀ N≥ T,∃ S : Finset (ℤ × ℤ),S.card^(d+1)≤ N^d ∧
      ∀ a q,Chain N L a q → (∀ i< L,(a i)^k≤ N^(k-1)*(q i)^k) →
        ∃ i< L,((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i) ∈ S :=
  (cover k p h).differences

open SigmaSpruce (recover)
open SigmaSieve (later definite)

def decode (x : ℕ) : ℕ × ℕ × ℕ :=
  let z := recover x
  (min z.1 z.2,min (later z).1 (later z).2,
    min (later (later z)).1 (later (later z)).2)

def tripleMin (q a : ℕ → ℕ) (i : ℕ) :=
  (min (q i) (a i),min (q (i+1)) (a (i+1)),min (q (i+2)) (a (i+2)))

lemma decoded {N i : ℕ} (c : Chain N L a q) (g : i+2≤ L) :
    decode (a i*q i^2) = tripleMin q a i := by
  obtain ⟨b,r,_⟩ := c.1 i (by omega)
  simp only [decode,SigmaSpruce.pair r b,definite (c.edge (show i< L by omega)),
    definite (c.edge (show i+1< L by omega)),tripleMin]

#print axioms Covers.differences
#print axioms differences
#print axioms decode
#print axioms tripleMin
#print axioms decoded
end
end SigmaRowan

/-! One extra edge suffices to hit triples of consecutive minima under precisely the same ratio hypothesis. -/

namespace SigmaRowan
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHazel (Ratio)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}

theorem Covers.minima (c₀ : Covers P h) :
    ∃ L d T : ℕ,h< L ∧ 0< d ∧ ∀ N≥ T,∃ S : Finset (ℕ × ℕ × ℕ),
      S.card^(d+1)≤ N^d ∧ ∀ a q,Chain N (L+1) a q → P N L a q →
      ∃ i< L,tripleMin q a i∈S := by
  obtain ⟨L,t,E,⟨d,c⟩,f⟩ := c₀
  obtain ⟨T,r⟩ := eventually_atTop.1 (c.and f)
  refine ⟨L,d+1,max 1 T,t,by omega,fun N n => ?_⟩
  have z := r N (by omega)
  refine ⟨(E N).image decode,?_,?_⟩
  · apply (Nat.pow_le_pow_left card_image_le _).trans
    exact SigmaPrefixList.relax (m:=d+1) (k:=d+1+1) (by omega) (by omega) z.1 (by omega)
  intro a q b y
  by_contra! m
  apply z.2 a q
  have l : Chain N L a q :=
    ⟨fun i o => b.1 i (by omega),fun i o => b.2 i (by omega)⟩
  refine ⟨l,y,fun i j t => m i j (mem_image.mpr ⟨_,t,decoded b (by omega)⟩)⟩

theorem minima (k : ℕ) (p : 3≤ k) :
    ∃ L d T : ℕ,2≤ L ∧ 0< d ∧ ∀ N≥ T,∃ S : Finset (ℕ × ℕ × ℕ),
      S.card^(d+1)≤ N^d ∧ ∀ a q,Chain N L a q →
      (∀ i,i+1< L → (a i)^k≤ N^(k-1)*(q i)^k) →
      ∃ i,i+2≤ L ∧ (min (q i) (a i),min (q (i+1)) (a (i+1)),min (q (i+2)) (a (i+2)))∈S := by
  obtain ⟨L,d,T,t,w,f⟩ := (cover k p 0).minima
  refine ⟨L+1,d,T,by omega,w,fun N n => ?_⟩
  obtain ⟨S,b,r⟩ := f N n
  refine ⟨S,b,fun a q s y => ?_⟩
  obtain ⟨i,g,l⟩ := r _ _ s (fun j o => y j (by omega))
  exact ⟨i,by omega,l⟩

#print axioms Covers.minima
#print axioms minima
end
end SigmaRowan

/-! Either a chain has a full interval of small ratios or large ratios recur with bounded gaps. -/

namespace SigmaRowan
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHazel (Ratio)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}

open SigmaOak (High Hit)
variable {α β : ℕ}

def Hard (α β k h N L : ℕ) (a q : ℕ → ℕ) :=
  High α β N L a ∧
    ∀ i,i+h≤ L → ∃ j< h,N^(k-1)*(q (i+j))^k < (a (i+j))^k

def Restricted (P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop) : Prop :=
  ∃ L d T : ℕ,0< L ∧ 0< d ∧ ∀ N≥ T,∃ S : Finset (ℤ × ℤ),S.card^(d+1)≤ N^d ∧
    ∀ a q,Chain N L a q → P N L a q →
      ∃ i< L,((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i)∈S

lemma include_all (x : Hit (fun _ _ _ => True)) : Restricted P := by
  obtain ⟨L,d,T,m,g,y⟩ := x
  refine ⟨L,d,T,m,g,fun N n => ?_⟩
  obtain ⟨S,r,c⟩ := y N n
  exact ⟨S,r,fun a q b _ => c a q b trivial⟩

lemma find {n : ℕ} (v : High α β n L a) (w : ¬Hard α β k h n L a q) :
    ∃ i,i+h≤ L ∧ Low k n h (shift a i) (shift q i) := by
  unfold Hard at w
  have g : ¬(∀ i,i+h≤L → ∃ j<h,n^(k-1)*(q (i+j))^k < (a (i+j))^k) :=
    fun z => w ⟨v,z⟩
  push Not at g
  obtain ⟨i,r,t⟩ := g
  exact ⟨i,r,fun j y => t j y⟩

#print axioms Hard
#print axioms Restricted
#print axioms include_all
#print axioms find
end
end SigmaRowan

/-! It suffices to impose simultaneously large adjacent cofactor products and recurrent large ratios. -/

namespace SigmaRowan
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHazel (Ratio)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}

open SigmaOak (High Hit)

theorem reduction (k : ℕ) (p : 3≤ k) :
    ∃ h : ℕ,0< h ∧ ∀ α β : ℕ,α<β →
    (Hit (fun _ _ _ => True) ↔ Restricted (Hard α β k h)) := by
  obtain ⟨h,e,B,z,_,f⟩ := differences k p 0
  refine ⟨h,z,fun α β t => ⟨include_all,?_⟩⟩
  rintro ⟨L,d,T,m,g,y⟩
  apply (SigmaOak.reduction t).mpr
  choose! S r s using y
  choose! U u v using f
  have i : RareList S := ⟨d,eventually_atTop.mpr ⟨T,r⟩⟩
  have j : RareList U := ⟨e,eventually_atTop.mpr ⟨B,u⟩⟩
  obtain ⟨V,⟨w,b⟩,a₀,b₀⟩ := SigmaSpruce.both i j
  obtain ⟨F,o⟩ := eventually_atTop.mp b
  refine ⟨L,w+1,max (max T B) (max F 1),m,by omega,fun N n => ⟨V N,?_,?_⟩⟩
  · exact SigmaPrefixList.relax (m:=w+1) (k:=w+1+1) (by omega) (by omega)
      (o N (by omega)) (by omega)
  intro a q c y₀
  by_cases l : Hard α β k h N L a q
  · obtain ⟨i,o,i'⟩ := s N (by omega) a q c l
    exact ⟨i,o,a₀ N i'⟩
  obtain ⟨i,o,i'⟩ := find y₀ l
  obtain ⟨x,u',w'⟩ := v N (by omega) _ _ (SigmaKey.cut c o) i'
  refine ⟨i+x,by omega,b₀ N ?_⟩
  simpa only [shift,←Nat.add_assoc] using w'

#print axioms reduction
end
end SigmaRowan
