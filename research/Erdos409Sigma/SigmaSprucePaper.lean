import SigmaPinePaper
import SigmaCofactorLists

/-! Power-saving exceptions and common equations in three signed differences. -/

/-! Specialize a lower rank in a sampled interval to a common equation of the same arity. -/

namespace SigmaSpruce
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
open SigmaPine (Light State late late_view Source Rich)
open SigmaFir (Budget Poly Proper Hit Local free)
open SigmaCofactor (RareList rare_empty)
open SigmaChord (advance sample level pos read_sample)
variable {k L M : ℕ} {V W : ℕ → Finset (Poly d)} {E : ℕ → Finset ℕ}
variable {G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ}
variable {B : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}

lemma point [Fintype J] (g : Local m G) (l : Tendsto N u atTop)
    (h : ¬Rich (d+1) l τ a q (m+1) i) (k : ℕ) :
    ∃ V : ℕ → Finset (SigmaFir.Poly (d + 1)),Budget k V ∧ ∀ᶠ n in u,∃ p∈V (N n),
      Hit (G (view τ a (τ^[i] n)) (view τ q (τ^[i] n))) p := by
  let v := fun n => G (view τ a (τ^[i] n)) (view τ q (τ^[i] n))
  have f (s : Fin (d+1) → J) : ¬AlgebraicIndependent (lookup l plain)
      (fun j => liftQ u (fun n => v n (s j))) :=
    SigmaFir.dependent (d:=d) (K:=Tables l) (move u τ (raw (m+1) τ a q) i)
      (fun t r => h ⟨t,r⟩) _ (fun j => g l i (s j))
  obtain ⟨F,D,b,h⟩ := SigmaFir.common v f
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
end SigmaSpruce

/-! Encode finite counterexamples with a state exception set and a polynomial menu. -/

namespace SigmaSpruce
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
open SigmaPine (Light State late late_view Source Rich)
open SigmaFir (Budget Poly Proper Hit Local free)
open SigmaCofactor (RareList rare_empty)
open SigmaChord (advance sample level pos read_sample)
variable {k L M : ℕ} {V W : ℕ → Finset (Poly d)} {E : ℕ → Finset ℕ}
variable {G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ}
variable {B : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}

def Often (d D h n L : ℕ) (a q : ℕ → ℕ) :=
  ∀ i,i+h≤ L → ∃ j≤ h,Light d D n a q (i+j)

structure Miss (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) (D h m n L : ℕ)
    (S : Finset (Poly d)) (E : Finset ℕ) (a q : ℕ → ℕ) : Prop where
  chain : SigmaSieve.Chain n L a q
  often : Often d D h n L a q
  skip : ∀ i,i< L → a i*q i^2 ∉ E
  miss : ∀ i,i+m≤ L → ∀ p∈S,¬Hit (G (shift a i) (shift q i)) p

def Represents (d D h : ℕ) (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) (m : ℕ)
    (N B : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) :=
  ∀ (n L : ℕ) (S : Finset (Poly d)) (E : Finset ℕ),(∃ a q,Miss G D h m n L S E a q) →
    ∃ r,N r=n ∧ B r=L ∧ Miss G D h m n L S E (A r) (Q r)

lemma select (d D h : ℕ) (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) (m : ℕ) :
    ∃ N B A Q,Represents d D h G m N B A Q := by
  obtain ⟨f,s⟩ := exists_surjective_nat (ℕ × ℕ × Finset (Poly d) × Finset ℕ)
  have w (n L : ℕ) (S : Finset (Poly d)) (E : Finset ℕ) (p : ∃ a q,Miss G D h m n L S E a q) :
      ∃ a q,Miss G D h m n L S E a q := p
  choose! a q e using w
  refine ⟨fun r => (f r).1,fun r => (f r).2.1,
    fun r => a (f r).1 (f r).2.1 (f r).2.2.1 (f r).2.2.2,
    fun r => q (f r).1 (f r).2.1 (f r).2.2.1 (f r).2.2.2,?_⟩
  intro n L S E p
  obtain ⟨r,g⟩ := s (n,L,S,E)
  exact ⟨r,by simpa [g] using e n L S E p⟩

def Covers (d D h : ℕ) (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) (k m : ℕ) :=
  ∃ L t R : ℕ,m< L ∧ ∀ᶠ n in atTop,∃ (S : Finset (Poly d)) (E : Finset ℕ),
    S.card^k≤ n ∧ Proper t S ∧ E.card^(R+1)≤ n^R ∧ ∀ a q,¬Miss G D h m n L S E a q

lemma escape (f : ¬Covers d D h G k m) (v : Budget k V) (p : RareList E) (t : ℕ) :
    ∃ n L,t≤ n ∧ t+m≤ L ∧ ∃ a q,Miss G D h m n L (V n) (E n) a q := by
  obtain ⟨e,g⟩ := v.bound
  obtain ⟨R,r⟩ := p
  by_contra! b
  refine f ⟨t+m+1,e,R,by omega,?_⟩
  filter_upwards [g,r,eventually_ge_atTop t] with n w z y
  exact ⟨V n,E n,w.1,w.2,z,b n _ y (Nat.le_succ _)⟩

#print axioms select
#print axioms escape
end
end SigmaSpruce

/-! The simultaneous avoidance family is stable under forward motion. -/

namespace SigmaSpruce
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
open SigmaPine (Light State late late_view Source Rich)
open SigmaFir (Budget Poly Proper Hit Local free)
open SigmaCofactor (RareList rare_empty)
open SigmaChord (advance sample level pos read_sample)
variable {k L M : ℕ} {V W : ℕ → Finset (Poly d)} {E : ℕ → Finset ℕ}
variable {G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ}
variable {B : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}

lemma Miss.mono {n : ℕ} {P P' : Finset (Poly d)} {E E' : Finset ℕ}
    (s : Miss G D h m n L P E a q) (p : P' ⊆ P) (w : E' ⊆ E) :
    Miss G D h m n L P' E' a q :=
  ⟨s.chain,s.often,fun i l r => s.skip i l (w r),fun i l _ e => s.miss i l _ (p e)⟩

lemma both {I : Type} {V W : ℕ → Finset I} (b : RareList V) (c : RareList W) :
    ∃ U : ℕ → Finset I,RareList U ∧ (∀ n,V n ⊆ U n) ∧ ∀ n,W n ⊆ U n :=
  ⟨_,b.union c,fun _ => subset_union_left,fun _ => subset_union_right⟩

def avoid (d D h : ℕ) (G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ) (k m : ℕ)
    (N B : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) : Filter ℕ where
  sets := {Z | ∃ (t : ℕ) (V : ℕ → Finset (Poly d)) (E : ℕ → Finset ℕ),
    Budget k V ∧ RareList E ∧
    ∀ n,t≤ N (level n) → pos n+t+m≤ B (level n) →
      Miss G D h m (N (level n)) (B (level n))
        (V (N (level n))) (E (N (level n))) (A (level n)) (Q (level n)) → n∈Z}
  univ_sets := ⟨0,_,_,free k,rare_empty,fun _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro Z Y ⟨t,V,E,b,r,h⟩ e
    exact ⟨t,V,E,b,r,fun n l p s => e (h n l p s)⟩
  inter_sets := by
    rintro Z Y ⟨t,V,E,b,r,s⟩ ⟨j,W,H,c,u,g⟩
    obtain ⟨U,l,r₁,r₂⟩ := both r u
    refine ⟨max t j,_,U,b.union c,l,?_⟩
    intro n f p z
    exact ⟨s n (by omega) (by omega) (z.mono subset_union_left (r₁ _)),
      g n (by omega) (by omega) (z.mono subset_union_right (r₂ _))⟩

theorem stable (r : Represents d D h G m N B A Q) (f : ¬Covers d D h G k m) :
    SigmaChord.Stable advance (avoid d D h G k m N B A Q) := by
  constructor
  · rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    rintro ⟨t,V,E,v,s,p⟩
    obtain ⟨n,L,b,c,w⟩ := escape f v s t
    obtain ⟨j,i,y,z⟩ := r n L (V n) (E n) w
    have x : level (Nat.pair j 0)=j := by simp [level]
    exact p (Nat.pair j 0) (by rwa [x,i]) (by simpa [x,y,pos] using c) (by rwa [x,i,y])
  rintro Z ⟨t,V,E,v,s,p⟩
  apply Filter.mem_map.mpr
  refine ⟨t+1,V,E,v,s,?_⟩
  intro n l e u
  have x : level (advance n)=level n := by simp [advance,level]
  have y : pos (advance n)=pos n+1 := by simp [advance,pos]
  exact p (advance n) (by rw [x];omega) (by rw [x,y];omega) (by rwa [x])

#print axioms both
#print axioms Miss.mono
#print axioms stable
end
end SigmaSpruce

/-! Every ultrafilter on the avoiding family sees broad states at all fixed indices. -/

namespace SigmaSpruce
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
open SigmaPine (Light State late late_view Source Rich)
open SigmaFir (Budget Poly Proper Hit Local free)
open SigmaCofactor (RareList rare_empty)
open SigmaChord (advance sample level pos read_sample)
variable {k L M : ℕ} {V W : ℕ → Finset (Poly d)} {E : ℕ → Finset ℕ}
variable {G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ}
variable {B : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}

theorem source (w : (u : Filter ℕ)≤ avoid d D h G k m N B A Q) :
    Source u (N ∘ level) advance (sample A) (sample Q) d D h := by
  constructor
  · constructor
    · apply tendsto_atTop.2
      intro t
      exact w ⟨t,_,_,free k,rare_empty,fun _ s _ _ => s⟩
    intro j
    apply w
    refine ⟨j,_,_,free k,rare_empty,?_⟩
    intro n _ b t
    change SigmaSieve.Chain _ _ _ _
    rw [read_sample,read_sample]
    exact SigmaKey.cut t.chain (by omega)
  · intro i r E c
    apply w
    refine ⟨i+1,_,E,free k,⟨r,c⟩,?_⟩
    intro n _ b t
    change State advance (sample A) (sample Q) i n∉E (N (level n))
    rw [State,read_sample,read_sample]
    exact t.skip (pos n+i) (by omega)
  apply w
  refine ⟨h,_,_,free k,rare_empty,?_⟩
  intro n _ b t
  change ∃ j≤ h,Light d D (N (level n)) (view advance (sample A) n) (view advance (sample Q) n) j
  rw [read_sample,read_sample]
  exact t.often (pos n) (by omega)

#print axioms source
end
end SigmaSpruce

/-! A finite family with bounded waits admits a power-saving exceptional set and short polynomial menus. -/

namespace SigmaSpruce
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
open SigmaPine (Light State late late_view Source Rich)
open SigmaFir (Budget Poly Proper Hit Local free)
open SigmaCofactor (RareList rare_empty)
open SigmaChord (advance sample level pos read_sample)
variable {k L M : ℕ} {V W : ℕ → Finset (Poly d)} {E : ℕ → Finset ℕ}
variable {G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ}
variable {B : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}

lemma shift_twice (a : ℕ → ℕ) (i j : ℕ) : shift (shift a i) j=shift a (i+j) := by
  funext k
  simp only [shift,Nat.add_assoc]

theorem cover [Fintype J] (g : Local m G) (p : 0< D) (h k d : ℕ) :
    Covers (d+1) D h G k m := by
  by_contra f
  obtain ⟨N,B,A,Q,r⟩ := select (d+1) D h G m
  have b := stable r f
  have a : ∀ n,(N ∘ level) (advance n)=(N ∘ level) n := by
    simp [advance,level]
  obtain ⟨u,H,i,v⟩ := SigmaPine.reduce b a (Nat.succ_pos d) p (fun _ e => source e) (m+1)
  obtain ⟨V,z₀,y⟩ := point g (source H).paths.top v k
  have z : ∀ᶠ n in Filter.map (advance^[i]) (u : Filter ℕ),∀ p∈V ((N ∘ level) n),
      ¬Hit (G (view advance (late advance (sample A) h) n) (view advance (late advance (sample Q) h) n)) p := by
    apply b.iterate H i
    refine ⟨h,V,_,z₀,rare_empty,?_⟩
    intro n _ a t
    change ∀ p∈V (N (level n)),¬Hit (G _ _) p
    rw [late_view,late_view,read_sample,read_sample,shift_twice,shift_twice]
    exact t.miss _ (by omega)
  obtain ⟨n,⟨p,hp,e⟩,t⟩ := (y.and (Filter.eventually_map.mp z)).exists
  have e₀ : (N ∘ level) (advance^[i] n)=(N ∘ level) n := by
    clear t hp e y v z
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',a,ih]
  rw [e₀] at t
  exact t p hp e

#print axioms shift_twice
#print axioms cover
end
end SigmaSpruce

/-! One exceptional state contributes at most one adjacent signed pair. -/

namespace SigmaSpruce
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain later definite)
variable {N L j : ℕ} {a q : ℕ → ℕ}

def recover (x : ℕ) : ℕ × ℕ :=
  if h : ∃ p : ℕ × ℕ,p.1.Prime ∧ p.2*p.1^2=x then h.choose else (0,0)

lemma pair {r b : ℕ} (v : r.Prime) (w : b.Prime) : recover (b*r^2)=(r,b) := by
  unfold recover
  split
  · rename_i t
    obtain ⟨i,j⟩ := SigmaPairTarget.unique_pair v w t.choose_spec.1 t.choose_spec.2
    exact Prod.ext i j
  · rename_i t
    exact (t ⟨(r,b),v,rfl⟩).elim

def difference (x : ℕ) : ℤ × ℤ :=
  ((↑(later (recover x)).1:ℤ)-(recover x).1,(↑(later (recover x)).2:ℤ)-(recover x).2)

lemma edge (h : Chain N L a q) (p : j < L) :
    difference (a j*q j^2)=((q (j+1):ℤ)-q j,(a (j+1):ℤ)-a j) := by
  obtain ⟨b,c,_⟩ := h.1 j p.le
  unfold difference
  rw [pair c b,definite (h.edge p)]

#print axioms pair
#print axioms edge
end
end SigmaSpruce

/-! A common ternary polynomial or a power-saving list of actual adjacent differences. -/

namespace SigmaSpruce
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
open SigmaPine (Light State late late_view Source Rich)
open SigmaFir (Budget Poly Proper Hit Local free)
open SigmaCofactor (RareList rare_empty)
open SigmaChord (advance sample level pos read_sample)
variable {k L M : ℕ} {V W : ℕ → Finset (Poly d)} {E : ℕ → Finset ℕ}
variable {G : (ℕ → ℕ) → (ℕ → ℕ) → J → ℚ}
variable {B : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
open SigmaRank (Available find_tag)

theorem three_differences (p : 0< D) (h k m : ℕ) :
    ∃ L t R T : ℕ,m< L ∧ ∀ n≥ T,∃ (S : Finset (MvPolynomial (Fin 3) ℚ)) (E : Finset (ℤ × ℤ)),
    S.card^k≤ n ∧ (∀ f∈S,f≠0 ∧ f.totalDegree≤ t) ∧ E.card^(R+1)≤ n^R ∧
    ∀ a q,SigmaSieve.Chain n L a q → Often 3 D h n L a q →
      (∃ i< L,((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i)∈E) ∨
      ∃ i,i+m≤ L ∧ ∃ f∈S,∀ x y : Fin 3 → ℕ,
        (∀ t,Available m (shift q i) (shift a i) (x t)) →
        (∀ t,Available m (shift q i) (shift a i) (y t)) →
        eval (fun t => (x t:ℚ)-y t) f=0 := by
  obtain ⟨L,t,R,b,z⟩ := cover (SigmaFir.signed_observable m) p h k 2
  obtain ⟨T,w⟩ := eventually_atTop.1 z
  refine ⟨L,t,R,T,b,fun n g => ?_⟩
  obtain ⟨S,E,c,d,e,f⟩ := w n g
  refine ⟨S,E.image difference,c,d,(Nat.pow_le_pow_left card_image_le _).trans e,?_⟩
  intro a q r s
  by_cases o : ∃ i< L,a i*q i^2∈E
  · obtain ⟨i,j,v⟩ := o
    exact .inl ⟨i,j,mem_image.mpr ⟨_,v,edge r j⟩⟩
  push Not at o
  right
  have v : ∃ i,i+m≤ L ∧ ∃ p∈S,Hit (SigmaKey.signed m (shift a i) (shift q i)) p := by
    by_contra! y
    exact f a q ⟨r,s,o,y⟩
  obtain ⟨i,j,F,y,u⟩ := v
  refine ⟨i,j,F,y,fun x y v w => ?_⟩
  choose l hl using fun t => find_tag (v t)
  choose r hr using fun t => find_tag (w t)
  simpa only [Function.comp_def,SigmaKey.signed,hl,hr] using u (fun t => (l t,r t))

#print axioms three_differences
end
end SigmaSpruce
