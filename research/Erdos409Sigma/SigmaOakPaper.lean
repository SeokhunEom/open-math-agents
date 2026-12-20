import SigmaAspenPaper
import SigmaSprucePaper

/-! It suffices to hit prime chains in which every adjacent product of cofactors is large. -/

/-! A delayed marked edge supplies the same independent pair on the original sample. -/

namespace SigmaOak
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
open SigmaAspen (Mark strong genes)
open SigmaCross (scope)
variable {α β : ℕ}

abbrev Good (α β : ℕ) (u : Ultrafilter ℕ) (N τ a : ℕ → ℕ) (j : ℕ) :=
  ∀ᶠ n in u,scope α β (N n) (view τ a n j) (view τ a n (j+1))

lemma marked (e : Paths u N (view τ q) (view τ a)) (w : Good α β u N τ a j) :
    ∀ᶠ n in u,Mark α β (N n) (view τ (late τ a j) n) (view τ (late τ q j) n) := by
  filter_upwards [(late_paths e j).run 3,w] with n t r
  refine ⟨t,t.edge (by decide),?_⟩
  rw [late_view]
  exact r

lemma free (e : Paths u N (view τ q) (view τ a)) (k : α<β)
    (b : Broad u N (State τ a q j)) (w : Good α β u N τ a j) :
    AlgebraicIndependent (Tables e.top)
      (genes u (view τ (late τ q j)) (view τ (late τ a j))) :=
  strong e.top k (marked e w) b

#print axioms marked
#print axioms free
end
end SigmaOak

/-! The exact rank bound is inherited by every delayed observation window. -/

namespace SigmaOak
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
open SigmaAspen (Mark strong genes)
open SigmaCross (scope)
variable {α β : ℕ}

lemma bound (e : Paths u N (view τ q) (view τ a))
    (k : α<β) (i : j≤ h)
    (b : Broad u N (State τ a q j)) (w : Good α β u N τ a j) :
    Bound u N τ (late τ a h) (late τ q h) 2 := by
  intro r s a₀
  let g : Fin 3 ≃ Option (Fin 2) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine SigmaAspen.rank (late_paths e j) b k (marked e w) (h+r) _ ?_ (a₀.comp g g.injective)
  intro z
  apply IntermediateField.le_acl
  apply IntermediateField.subset_adjoin
  change liftQ u (raw r τ (late τ a h) (late τ q h) (s (g z)))∈_
  rcases s (g z) with ⟨l,_|_⟩
  · refine .inl ⟨h-j+l.val,show h-j+l.val< h+r by omega,?_⟩
    apply congrArg (liftQ u)
    funext n
    exact congrArg Nat.cast (link i q τ n l.val).symm
  refine .inr ⟨h-j+l.val,show h-j+l.val< h+r by omega,?_⟩
  apply congrArg (liftQ u)
  funext n
  exact congrArg Nat.cast (link i a τ n l.val).symm

#print axioms bound
end
end SigmaOak

/-! A single marked edge inside a window witnesses rank two over all subpower tables. -/

namespace SigmaOak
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
open SigmaAspen (Mark strong genes)
open SigmaCross (scope)
variable {α β : ℕ}

lemma visible (e : Paths u N (view τ q) (view τ a))
    (k : α<β) (i : ℕ) (z : j≤ h)
    (b : Broad u N (State τ a q (h+i+j))) (w : Good α β u N τ a (h+i+j)) :
    Rich 2 e.top τ (late τ a h) (late τ q h) (h+1) i := by
  let g : Fin 2 ≃ Bool := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun t => (⟨j,Nat.lt_succ_of_le z⟩,g t),?_⟩
  convert! (free e k b w).comp g g.injective using 1
  funext t
  simp only [Function.comp_apply,read]
  cases g t <;> apply congrArg (liftQ u) <;> funext n <;>
    simp only [SigmaLime.pair, ite_true, Bool.false_eq_true, ite_false, SigmaLime.sequence,
      late_view,shift,← Nat.add_assoc,SigmaTables.atIndex,add_zero]

#print axioms visible
end
end SigmaOak

/-! Recurrent isolated marks would give two independent entries at each shift despite the rank drop. -/

namespace SigmaOak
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
open SigmaAspen (Mark strong genes)
open SigmaCross (scope)
variable {α β : ℕ}

structure Returns (u : Ultrafilter ℕ) (N τ a q : ℕ → ℕ) (α β h : ℕ) : Prop where
  paths : Paths u N (view τ q) (view τ a)
  broad : ∀ i,Broad u N (State τ a q i)
  often : ∀ i,∃ j≤ h,Good α β u N τ a (i+j)

theorem impossible (b : SigmaChord.Stable τ F) (c : ∀ n,N (τ n)=N n)
    (k : α<β) (e : ∀ u : Ultrafilter ℕ,(u : Filter ℕ)≤ F → Returns u N τ a q α β h) :
    False := by
  have g (u : Ultrafilter ℕ) (v : (u : Filter ℕ)≤ F) :
      Bound u N τ (late τ a h) (late τ q h) 2 := by
    obtain ⟨j,l,w⟩ := (e u v).often 0
    rw [zero_add] at w
    exact bound (e u v).paths k l ((e u v).broad j) w
  obtain ⟨u,y,i,t⟩ := SigmaPine.drop b c g (fun u z => late_paths (e u z).paths h) (h+1)
  obtain ⟨j,l,w⟩ := (e u y).often (h+i)
  exact t (visible (e u y).paths k i l ((e u y).broad _) w)

#print axioms impossible
end
end SigmaOak

/-! Encode a missed family with at least one small cofactor product in every prescribed block. -/

namespace SigmaOak
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCross (scope)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
variable {k L M α β h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}

def Often (α β h n L : ℕ) (a : ℕ → ℕ) :=
  ∀ i,i+h< L → ∃ j≤ h,scope α β n (a (i+j)) (a (i+j+1))

structure Miss (α β h n L : ℕ) (E : Finset ℕ) (a q : ℕ → ℕ) : Prop where
  chain : Chain n L a q
  often : Often α β h n L a
  skip : ∀ i,i< L → a i*q i^2 ∉ E

def Represents (α β h : ℕ) (N B : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) :=
  ∀ (n L : ℕ) (E : Finset ℕ),(∃ a q,Miss α β h n L E a q) →
    ∃ r,N r=n ∧ B r=L ∧ Miss α β h n L E (A r) (Q r)

lemma select (α β h : ℕ) : ∃ N B A Q,Represents α β h N B A Q := by
  obtain ⟨f,s⟩ := exists_surjective_nat (ℕ × ℕ × Finset ℕ)
  have w (n L : ℕ) (E : Finset ℕ) (p : ∃ a q,Miss α β h n L E a q) :
      ∃ a q,Miss α β h n L E a q := p
  choose! a q e using w
  refine ⟨fun r => (f r).1,fun r => (f r).2.1,
    fun r => a (f r).1 (f r).2.1 (f r).2.2,
    fun r => q (f r).1 (f r).2.1 (f r).2.2,?_⟩
  intro n L E p
  obtain ⟨r,g⟩ := s (n,L,E)
  exact ⟨r,by simpa [g] using e n L E p⟩

def Covers (α β h : ℕ) :=
  ∃ L : ℕ,h< L ∧ ∃ E : ℕ → Finset ℕ,RareList E ∧
    ∀ᶠ n in atTop,∀ a q,¬Miss α β h n L (E n) a q

lemma escape (f : ¬Covers α β h) (p : RareList E) (t : ℕ) :
    ∃ n L,t≤ n ∧ t< L ∧ ∃ a q,Miss α β h n L (E n) a q := by
  by_contra! b
  refine f ⟨h+t+1,by omega,E,p,?_⟩
  filter_upwards [eventually_ge_atTop t] with n y
  exact b n _ y (by omega)

#print axioms select
#print axioms escape
end
end SigmaOak

/-! Avoiding rare state lists along chains of unbounded length gives a stable nonempty filter. -/

namespace SigmaOak
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCross (scope)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
variable {k L M α β h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}

lemma Miss.mono {n : ℕ} {E E' : Finset ℕ}
    (s : Miss α β h n L E a q) (w : E' ⊆ E) : Miss α β h n L E' a q :=
  ⟨s.chain,s.often,fun i l r => s.skip i l (w r)⟩

def avoid (α β h : ℕ) (N B : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) : Filter ℕ where
  sets := {Z | ∃ (t : ℕ) (E : ℕ → Finset ℕ),RareList E ∧
    ∀ n,t≤ N (level n) → pos n+t< B (level n) →
      Miss α β h (N (level n)) (B (level n)) (E (N (level n))) (A (level n)) (Q (level n)) → n∈Z}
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

theorem stable (r : Represents α β h N B A Q) (f : ¬Covers α β h) :
    SigmaChord.Stable advance (avoid α β h N B A Q) := by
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
#print axioms stable
end
end SigmaOak

/-! A single power-saving state list meets every sufficiently long chain with bounded gaps between marks. -/

namespace SigmaOak
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCross (scope)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
variable {k L M α β h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}

theorem source (w : (u : Filter ℕ)≤ avoid α β h N B A Q) :
    Returns u (N ∘ level) advance (sample A) (sample Q) α β h := by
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
  by_contra! f
  have z (j : Fin (h+1)) : ∀ᶠ n in u,¬scope α β (N (level n))
      (view advance (sample A) n (i+j)) (view advance (sample A) n (i+j+1)) :=
    f j (Nat.le_of_lt_succ j.isLt)
  have y : ∀ᶠ n in u,∃ j≤ h,scope α β (N (level n))
      (view advance (sample A) n (i+j)) (view advance (sample A) n (i+j+1)) := by
    apply w
    refine ⟨i+h,_,rare_empty,?_⟩
    intro n _ b t
    change ∃ j≤ h,scope α β (N (level n))
      (view advance (sample A) n (i+j)) (view advance (sample A) n (i+j+1))
    rw [read_sample]
    simpa only [shift,←Nat.add_assoc] using t.often (pos n+i) (by omega)
  obtain ⟨n,⟨j,k,t⟩,p⟩ := (y.and (eventually_all.mpr z)).exists
  exact p ⟨j,Nat.lt_succ_of_le k⟩ t

theorem cover (k : α<β) (h : ℕ) : Covers α β h := by
  by_contra f
  obtain ⟨N,B,A,Q,r⟩ := select α β h
  exact impossible (stable r f) (by simp [advance,level]) k (fun _ z => source z)

#print axioms source
#print axioms cover
end
end SigmaOak

/-! Bounded gaps between small adjacent cofactor products give a common power-saving list of differences. -/

namespace SigmaOak
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCross (scope)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
variable {k L M α β h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}

def Hit (p : ℕ → ℕ → (ℕ → ℕ) → Prop) : Prop :=
  ∃ L d T : ℕ,0 < L ∧ 0 < d ∧ ∀ N ≥ T,∃ S : Finset (ℤ × ℤ),S.card^(d+1) ≤ N^d ∧
    ∀ a q,Chain N L a q → p N L a →
      ∃ i < L,((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i)∈ S

theorem differences (k : α<β) (h : ℕ) :
    ∃ L d T : ℕ,h< L ∧ 0< d ∧ ∀ N≥ T,∃ S : Finset (ℤ × ℤ),S.card^(d+1)≤ N^d ∧
      ∀ a q,Chain N L a q → Often α β h N L a →
        ∃ i< L,((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i) ∈ S := by
  obtain ⟨L,t,E,⟨d,c⟩,f⟩ := cover k h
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

def High (α β N L : ℕ) (a : ℕ → ℕ) :=
  ∀ i< L,N^(2*(β+α)) < (a i*a (i+1))^β

lemma locate (e : ¬Often α β h k L a) :
    ∃ i,i+h< L ∧ High α β k (h+1) (shift a i) := by
  unfold Often scope at e
  push Not at e
  obtain ⟨i,l,t⟩ := e
  refine ⟨i,l,fun j r => ?_⟩
  simpa only [shift,←Nat.add_assoc] using t j (Nat.le_of_lt_succ r)

#print axioms differences
#print axioms locate
end
end SigmaOak

/-! It suffices to treat chains where every single adjacent cofactor product is large. -/

namespace SigmaOak
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCross (scope)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
variable {k L M α β h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}

theorem reduction (k : α<β) : Hit (fun _ _ _ => True) ↔ Hit (High α β) := by
  constructor
  · rintro ⟨L,d,T,m,g,y⟩
    refine ⟨L,d,T,m,g,fun N n => ?_⟩
    obtain ⟨S,r,c⟩ := y N n
    exact ⟨S,r,fun a q b _ => c a q b trivial⟩
  rintro ⟨L,d,T,m,g,y⟩
  obtain ⟨P,e,B,p,_,f⟩ := differences k L
  choose! S r s using y
  choose! U u v using f
  have z : RareList S := ⟨d,eventually_atTop.mpr ⟨T,r⟩⟩
  have t : RareList U := ⟨e,eventually_atTop.mpr ⟨B,u⟩⟩
  obtain ⟨V,⟨w,b⟩,a₀,b₀⟩ := SigmaSpruce.both z t
  obtain ⟨F,j⟩ := eventually_atTop.mp b
  refine ⟨P,w+1,max (max T B) (max F 1),by omega,by omega,fun N n => ⟨V N,?_,?_⟩⟩
  · exact SigmaPrefixList.relax (m:=w+1) (k:=w+1+1) (by omega) (by omega) (j N (by omega))
      (by omega)
  intro a q b _
  by_cases l : Often α β L N P a
  · obtain ⟨i,o,i'⟩ := v N (by omega) a q b l
    exact ⟨i,o,b₀ N i'⟩
  obtain ⟨i,o,i'⟩ := locate l
  have h : Chain N L (shift a i) (shift q i) := SigmaKey.cut b (by omega)
  obtain ⟨p,u',w'⟩ := s N (by omega) _ _ h (fun j f => i' j (by omega))
  refine ⟨i+p,by omega,a₀ N ?_⟩
  simpa only [shift,←Nat.add_assoc] using w'

#print axioms reduction
end
end SigmaOak
