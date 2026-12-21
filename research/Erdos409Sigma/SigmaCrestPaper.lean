import SigmaKelpPaper
import SigmaAlderPaper

/-! Short hitting lists with a relative cofactor saving and the residual large-cofactor cases. -/

/-! Three dependent consecutive pairs contradict broadness on a long run with small cofactors. -/

namespace SigmaCrest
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
open SigmaKelp (Limit width)
open SigmaAlder (Good Free after extend Anchor fixed long combine)
open SigmaRowan (as_run triple)
open SigmaSieve (Chain)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCofactor (Marked RareList)
variable {k t : ℕ} {A Q : ℕ → ℕ → ℕ}
variable {z H : ℕ}

lemma avoid (w : Paths u N Q A) (p : 0< k)
    (e : ∀ᶠ n in u,∀ i≤ width k+2,Limit k (N n) (A n i) (Q n i))
    (b : ∀ j≤2,Broad u N (SigmaCofactor.start Q A j))
    (m : ∀ j≤2,Marked u N (atIndex Q j) (atIndex A j) ((12*24)*2)) : False := by
  obtain ⟨n,D,t,f,g⟩ := SigmaCofactor.triple_list m
  obtain ⟨L,v⟩ := eventually_atTop.mp ((SigmaKelp.marked k n p).and t)
  choose! J E j a r using
    fun s (l : L≤ s) => (v s l).1 (D s) (v s l).2 (f s)
  have h : ∀ᶠ s in atTop,(J s).card^48≤ s^47 := eventually_atTop.mpr ⟨L,j⟩
  have z : ∀ᶠ s in atTop,(E s).card^(23+1)≤ s^23 := eventually_atTop.mpr ⟨L,a⟩
  have u₀ := eventually_all.mpr (fun i : Fin 3 =>
    (b i (by omega) 47 _ h).and (b i (by omega) _ _ z))
  obtain ⟨i,o,y,c,l,d⟩ :=
    (g.and ((w.top.eventually (eventually_ge_atTop L)).and
      ((w.run (width k+2)).and (e.and u₀)))).exists
  have s : SigmaAtlas.Residues (Q i) :=
    ⟨(c.1 1 (by omega)).2.2.2.2.1,(c.1 2 (by omega)).2.2.2.2.1⟩
  have m (j : ℕ) (u : j≤ width k+2) :
      Limit k (N i) (A i j) (Q i j) ∧ (Q i j)%3=2 ∧ (A i j)%3=1 := by
    obtain ⟨_,_,_,v₀,v₁,_⟩ := c.1 j u
    exact ⟨l j u,v₁,by omega⟩
  obtain ⟨q,t₀,y₀⟩ := r _ y _ _ (as_run c) s o m
  exact y₀.elim (d ⟨q,by omega⟩).1 (d ⟨q,by omega⟩).2

#print axioms avoid
end
end SigmaCrest

/-! Each block of small cofactors supplies a pair of independent observations. -/

namespace SigmaCrest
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
open SigmaKelp (Limit width)
open SigmaAlder (Good Free after extend Anchor fixed long combine)
open SigmaRowan (as_run triple)
open SigmaSieve (Chain)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCofactor (Marked RareList)
variable {k t : ℕ} {A Q : ℕ → ℕ → ℕ}
variable {z H : ℕ}

def Block (k n : ℕ) (a q : ℕ → ℕ) (i : ℕ) :=
  ∀ j≤ width k+2,Limit k n (a (i+j)) (q (i+j))

def Visible (k : ℕ) (u : Ultrafilter ℕ) (N τ a q : ℕ → ℕ) (i : ℕ) :=
  ∀ᶠ n in u,Block k (N n) (view τ a n) (view τ q n) i

lemma local_rank (e : Paths u N (view τ q) (view τ a)) (p : 0< k)
    (b : ∀ i,Broad u N (State τ a q i)) (w : Visible k u N τ a q i) :
    Rich 2 e.top τ a q 3 i := by
  by_contra x
  refine avoid (late_paths e i) p ?_ ?_ (triple e.top x _)
  · filter_upwards [w] with n h
    rw [late_view,late_view]
    exact h
  intro j _
  refine (b (i+j)).map (fun z : ℕ × ℕ => z.2*z.1^2) (.of_forall fun n => ?_)
  rw [State,SigmaCofactor.start,late_view,late_view]
  rfl

#print axioms Block
#print axioms Visible
#print axioms local_rank
end
end SigmaCrest

/-! A recurring independent pair contradicts the dimension bound from a preceding anchor. -/

namespace SigmaCrest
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
open SigmaKelp (Limit width)
open SigmaAlder (Good Free after extend Anchor fixed long combine)
open SigmaRowan (as_run triple)
open SigmaSieve (Chain)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCofactor (Marked RareList)
variable {k t : ℕ} {A Q : ℕ → ℕ → ℕ}
variable {z H : ℕ}

structure Source (u : Ultrafilter ℕ) (N τ a q : ℕ → ℕ) (k D h H : ℕ) : Prop where
  paths : Paths u N (view τ q) (view τ a)
  broad : ∀ i,Broad u N (State τ a q i)
  anchor : ∃ j≤ h,Free D u N τ a q j
  see : ∀ i,∃ j≤ H,Visible k u N τ a q (i+j)

lemma Source.bound (b : Source u N τ a q k D h H) (p : 0< D) :
    Bound u N τ (late τ a h) (late τ q h) 2 := by
  obtain ⟨j,w,t⟩ := b.anchor
  exact after b.paths p w (b.broad j) t

lemma Source.rich (b : Source u N τ a q k D h H) (p : 0< k) (i : ℕ) :
    Rich 2 b.paths.top τ (late τ a h) (late τ q h) (H+3) i := by
  obtain ⟨j,w,t⟩ := b.see (h+i)
  refine extend (j:=j) (local_rank (late_paths b.paths h) p ?_ ?_) w
  · intro v
    refine (b.broad (h+v)).map id (.of_forall fun n => ?_)
    rw [id_eq,State,State,late_view,late_view]
    rfl
  · filter_upwards [t] with n u
    rw [late_view,late_view]
    simpa only [Block,shift,Nat.add_assoc] using u

theorem impossible (b : SigmaChord.Stable τ F) (c : ∀ n,N (τ n)=N n) (v : 0< D) (p : 0< k)
    (e : ∀ u : Ultrafilter ℕ,(u : Filter ℕ)≤ F → Source u N τ a q k D h H) : False := by
  obtain ⟨u,w,i,t⟩ := SigmaPine.drop b c (fun u y => (e u y).bound v)
    (fun u y => late_paths (e u y).paths h) (H+3)
  exact t ((e u w).rich p i)

#print axioms Source
#print axioms Source.bound
#print axioms Source.rich
#print axioms impossible
end
end SigmaCrest

/-! Use separate bounds on the gaps between anchors and the gaps between blocks. -/

namespace SigmaCrest
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaKelp (Limit width)
open SigmaAlder (Good Free after extend Anchor fixed long combine)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}

def Often (k D h H n L : ℕ) (a q : ℕ → ℕ) :=
  (∀ i,i+h< L → ∃ j≤ h,Anchor D n L a q (i+j)) ∧
    (∀ i,i+H+(width k+2)< L → ∃ j≤ H,Block k n a q (i+j))

theorem source (w : (u : Filter ℕ)≤ avoiding (Often k D h H) N B A Q) :
    Source u (N ∘ level) advance (sample A) (sample Q) k D h H := by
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
  · have e : ∀ᶠ n in u,∃ j≤ h,Anchor D (N (level n)) (B (level n))
        (A (level n)) (Q (level n)) (pos n+j) := by
      apply w
      exact ⟨h,_,rare_empty,fun n _ r t => t.test.1 (pos n) r⟩
    obtain ⟨j,l,r⟩ := fixed e
    refine ⟨j,l,?_⟩
    intro s t
    filter_upwards [r,long w (j+s+1),long w (j+t+1)] with n x y z
    rw [Good,read_sample,read_sample]
    simpa only [Good,shift,Nat.add_assoc,Function.comp_apply] using
      x (pos n+(j+s+1)) (pos n+(j+t+1)) (by omega) (by omega) y z
  intro i
  apply fixed
  apply w
  refine ⟨i+H+(width k+2),_,rare_empty,?_⟩
  intro n _ y t
  obtain ⟨j,b,e⟩ := t.test.2 (pos n+i) (by omega)
  refine ⟨j,b,?_⟩
  rw [read_sample,read_sample]
  simpa only [Block,shift,Nat.add_assoc,Function.comp_apply] using e

theorem cover (p : 0< k) (v : 0< D) (h H z : ℕ) :
    Covers (Often k D h H) z := by
  by_contra f
  obtain ⟨N,B,A,Q,r⟩ := select (Often k D h H)
  exact impossible (stable r f) (by simp [advance,level]) v p (fun _ y => source y)

#print axioms Often
#print axioms source
#print axioms cover
end
end SigmaCrest

/-! A saving against the square at all later inputs reduces the three-prime test to one cofactor bound. -/

namespace SigmaCrest
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaKelp (Limit width)
open SigmaAlder (Good Free after extend Anchor fixed long combine)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}

def Strong (k n a : ℕ) := a^(2*k) ≤ n^(4*k+1)

lemma test {a q n : ℕ} (e : Limit k n a q) :
    (a*q^2)^k*n ≤ q^(4*k) := by
  rw [mul_pow,mul_right_comm]
  apply (Nat.mul_le_mul_right _ e).trans
  rw [←pow_add,←pow_mul,show 2*(k+k)=4*k by omega]

lemma mass {x n q r s : ℕ}
    (i : x^(2*k) ≤ n^(4*k+1)*q^(4*k))
    (j : x^k*n ≤ r^(4*k))
    (t : x^k*n ≤ s^(4*k)) (p : 0 < n) :
    x^(4*k)*n ≤ (n*q*(r*s))^(4*k) := by
  apply Nat.le_of_mul_le_mul_right _ p
  calc
    _ = x^(2*k)*((x^k*n)*(x^k*n)) := by
      rw [show 4*k=2*k+(k+k) by omega,pow_add,pow_add x k];ring
    _ ≤ n^(4*k+1)*q^(4*k)*(r^(4*k)*s^(4*k)) := Nat.mul_le_mul i (Nat.mul_le_mul j t)
    _ = _ := by rw [pow_succ,mul_pow,mul_pow,mul_pow];ring

lemma Strong.test {a q n : ℕ} (e : Strong k n a) :
    (a*q^2)^(2*k) ≤ n^(4*k+1)*q^(4*k) := by
  rw [mul_pow,←pow_mul,show 2*(2*k)=4*k by omega]
  exact Nat.mul_le_mul_right _ e

#print axioms Strong
#print axioms test
#print axioms mass
#print axioms Strong.test
end
end SigmaCrest

/-! Combine uniform power savings with recurrent upper bounds for the cofactor. -/

namespace SigmaCrest
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaKelp (Limit width)
open SigmaAlder (Good Free after extend Anchor fixed long combine)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}

def Mild (k n L : ℕ) (a q : ℕ → ℕ) := ∀ i< L,Limit k n (a i) (q i)

def Repeated (k h n L : ℕ) (a _q : ℕ → ℕ) :=
  ∀ i,i+h< L → ∃ j≤ h,Strong k n (a (i+j))

def Uneven (k h n L : ℕ) (a q : ℕ → ℕ) :=
  Mild k n L a q ∧ Repeated k h n L a q

lemma sufficient {n : ℕ} (e : Chain n L a q) (x : Uneven k h n L a q) :
    Often k (4*k) h 0 n L a q := by
  constructor
  · intro i j
    obtain ⟨b,l,w⟩ := x.2 i j
    refine ⟨b,l,?_⟩
    intro r s v t u y
    have f := SigmaRowan.as_run e
    apply mass (k:=k) (w.test (q:=q (i+b)))
    · exact (Nat.mul_le_mul_right n (Nat.pow_le_pow_left (f.grows v u.le).le k)).trans (test (x.1 r u))
    · exact (Nat.mul_le_mul_right n (Nat.pow_le_pow_left (f.grows t y.le).le k)).trans (test (x.1 s y))
    · by_contra! x
      have g := f.row 0 (Nat.zero_le _)
      have u := g.size
      rw [show n=0 by omega,zero_pow (by decide)] at u
      exact (Nat.mul_pos g.primeA.pos (pow_pos g.primeQ.pos 2)).not_ge u
  intro i j
  exact ⟨0,le_rfl,fun r l => x.1 _ (by omega)⟩

theorem cover_test (p : 0< k) (h z : ℕ) : Covers (Uneven k h) z := by
  obtain ⟨L,l,E,r,w⟩ := cover p (show 0<4*k by omega) h 0 z
  refine ⟨L,l,E,r,?_⟩
  filter_upwards [w] with n g
  exact fun a q t => g a q ⟨t.chain,sufficient t.chain t.test,t.skip⟩

theorem differences (p : 0< k) (h z : ℕ) :
    ∃ L d T : ℕ,z< L ∧ 0< d ∧ ∀ N≥ T,∃ S : Finset (ℤ × ℤ),S.card^(d+1)≤ N^d ∧
      ∀ a q,Chain N L a q → Uneven k h N L a q →
        ∃ i< L,((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i)∈S :=
  (cover_test p h z).differences

theorem minima (p : 0< k) (h : ℕ) :
    ∃ L d T : ℕ,2≤ L ∧ 0< d ∧ ∀ N≥ T,∃ S : Finset (ℕ × ℕ × ℕ),
      S.card^(d+1)≤ N^d ∧ ∀ a q,Chain N L a q →
      Uneven k h N (L-1) a q →
      ∃ i,i+2≤ L ∧ (min (q i) (a i),min (q (i+1)) (a (i+1)),min (q (i+2)) (a (i+2)))∈S := by
  obtain ⟨L,d,T,t,w,f⟩ := (cover_test p h 0).minima
  refine ⟨L+1,d,T,by omega,w,fun N n => ?_⟩
  obtain ⟨S,b,r⟩ := f N n
  refine ⟨S,b,fun a q s y => ?_⟩
  obtain ⟨i,g,l⟩ := r _ _ s y
  exact ⟨i,by omega,l⟩

#print axioms Mild
#print axioms Repeated
#print axioms Uneven
#print axioms sufficient
#print axioms cover_test
#print axioms differences
#print axioms minima
end
end SigmaCrest

/-! Separate chains with uniformly large cofactors from chains frequently violating the power saving. -/

namespace SigmaCrest
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaKelp (Limit width)
open SigmaAlder (Good Free after extend Anchor fixed long combine)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}
open SigmaRowan (Restricted include_all)
open SigmaOak (High Hit)
variable {α β : ℕ}

def Strip (k n a q : ℕ) := Limit k n a q ∧ ¬ Strong k n a

def Band (k n L : ℕ) (a q : ℕ → ℕ) :=
  ∀ i< L,Strip k n (a i) (q i)

lemma divide {n : ℕ} (r : Mild k n L a q) :
    Uneven k M n L a q ∨ ∃ i,i+M≤ L ∧ Band k n M (shift a i) (shift q i) := by
  by_cases w : Repeated k M n L a q
  · exact .inl ⟨r,w⟩
  unfold Repeated at w
  push Not at w
  obtain ⟨i,t,g⟩ := w
  exact .inr ⟨i,by omega,fun j y => ⟨r _ (by omega),g j y.le⟩⟩

theorem band_iff (p : 0< k) : Restricted (Mild k) ↔ Restricted (Band k) := by
  constructor
  · rintro ⟨L,d,T,m,g,y⟩
    refine ⟨L,d,T,m,g,fun N n => ?_⟩
    obtain ⟨S,r,c⟩ := y N n
    exact ⟨S,r,fun a q b l => c a q b (fun i j => (l i j).1)⟩
  rintro ⟨M,u⟩
  obtain ⟨L,l⟩ := differences p M 0
  exact ⟨L,combine (P₁:=Uneven k M) (P₂:=Band k) l u (fun _ _ _ => divide)⟩

def Hard (α β k h n L : ℕ) (a q : ℕ → ℕ) :=
  High α β n L a ∧ ∀ i,i+h≤ L → ∃ j< h,¬Limit k n (a (i+j)) (q (i+j))

lemma split {n : ℕ} (r : High α β n L a) :
    Hard α β k M n L a q ∨ ∃ i,i+M≤ L ∧ Mild k n M (shift a i) (shift q i) := by
  by_cases w : ∀ i,i+M≤ L → ∃ j< M,¬Limit k n (a (i+j)) (q (i+j))
  · exact .inl ⟨r,w⟩
  push Not at w
  obtain ⟨i,t,g⟩ := w
  exact .inr ⟨i,t,fun j y => g j y⟩

theorem reduction (p : 0< k) (t : α<β) :
    Hit (fun _ _ _ => True) ↔ Restricted (Band k) ∧ ∀ h:ℕ,0< h → Restricted (Hard α β k h) := by
  constructor
  · exact fun v => ⟨include_all v,fun _ _ => include_all v⟩
  rintro ⟨b,r⟩
  obtain ⟨M,d,T,m,f,x⟩ := (band_iff p).mpr b
  obtain ⟨L,l⟩ := r M m
  apply (SigmaOak.reduction t).mpr
  exact ⟨L,combine (P:=fun n i a _ => High α β n i a) (P₁:=Hard α β k M) (P₂:=Mild k)
    l ⟨d,T,m,f,x⟩ (fun _ _ _ => split)⟩

#print axioms Strip
#print axioms Band
#print axioms divide
#print axioms band_iff
#print axioms Hard
#print axioms split
#print axioms reduction
end
end SigmaCrest

/-! The remaining cofactor strip forces a strict lower bound on the state as well as a narrower range for the base. -/

namespace SigmaCrest
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaKelp (Limit width)
open SigmaAlder (Good Free after extend Anchor fixed long combine)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}
open SigmaRowan (Restricted include_all)
open SigmaOak (High Hit)
variable {α β : ℕ}

lemma Strip.sizes {n a q : ℕ} (r : Strip k n a q) (p : 0 < k) (u : 1 < n) (x : a*q^2 ≤ n^5) :
    2 < k ∧ n^(4*k+2) < (a*q^2)^k ∧ n^(4*k+3) < q^(4*k) ∧
    q^(4*k) < n^(6*k-1) ∧ n^2 < a ∧ a < q^2 := by
  have f : n^(4*k+1) < a^(2*k) := lt_of_not_ge r.2
  have b : a^k*n ≤ (q^2)^k := r.1
  have l : n^(4*k+2) < (a*q^2)^k := by
    calc
      _ = n^(4*k+1)*n := pow_succ n _
      _ < a^(2*k)*n := Nat.mul_lt_mul_of_pos_right f (by omega)
      _ = a^k*(a^k*n) := by rw [two_mul,pow_add,mul_assoc]
      _ ≤ _ := by rw [mul_pow];exact Nat.mul_le_mul_left _ b
  have a₀ : n^2 < a := by
    apply (Nat.pow_lt_pow_iff_left (show 2*k≠0 by omega)).mp
    rw [←pow_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) f
  have a₁ : a < q^2 := by
    apply (Nat.pow_lt_pow_iff_left p.ne').mp
    have y : 0 < a := by omega
    exact lt_of_lt_of_le ((lt_mul_of_one_lt_right (pow_pos y k) u)) b
  have d : 4*k+2 < 5*k := by
    have v := l.trans_le (Nat.pow_le_pow_left x k)
    rw [←pow_mul] at v
    exact (Nat.pow_lt_pow_iff_right u).mp v
  refine ⟨by omega,l,?_,?_,a₀,a₁⟩
  · have y := (Nat.mul_lt_mul_of_pos_right l (by omega : 0< n)).trans_le (test r.1)
    rw [←pow_succ] at y
    exact y
  · have v : 0 < q := by by_contra! z;rw [show q=0 by omega] at a₁;norm_num at a₁
    apply Nat.lt_of_mul_lt_mul_left _ (a:=n^(4*k+1))
    calc
      _ < a^(2*k)*q^(4*k) := Nat.mul_lt_mul_of_pos_right f (by positivity)
      _ = (a*q^2)^(2*k) := by rw [mul_pow,←pow_mul,show 2*(2*k)=4*k by omega]
      _ ≤ (n^5)^(2*k) := Nat.pow_le_pow_left x _
      _ = _ := by rw [←pow_mul,←pow_add,show 5*(2*k)=4*k+1+(6*k-1) by omega]

#print axioms Strip.sizes
end
end SigmaCrest

/-! At exponent two the first restricted problem disappears completely. -/

namespace SigmaCrest
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaKelp (Limit width)
open SigmaAlder (Good Free after extend Anchor fixed long combine)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}
open SigmaRowan (Restricted include_all)
open SigmaOak (High Hit)
variable {α β : ℕ}

theorem Band.bounded {n : ℕ} (f : Band k n L a q) (c : Chain n L a q)
    (p : 0 < k) (v : 1 < n) (j : i < L) :
    2 < k ∧ n^(4*k+2) < (a i*q i^2)^k ∧ n^(4*k+3) < q i^(4*k) ∧
    q i^(4*k) < n^(6*k-1) ∧ n^2 < a i ∧ a i < q i^2 :=
  (f i j).sizes p v (c.1 i j.le).2.2.2.2.2.2.2

theorem only_hard (t : α < β) :
    Hit (fun _ _ _ => True) ↔ ∀ h : ℕ,0 < h → Restricted (Hard α β 2 h) := by
  rw [reduction (by decide : 0 < (2:ℕ)) t]
  suffices b : Restricted (Band 2) from and_iff_right b
  refine ⟨1,1,2,by decide,by decide,fun N n => ⟨∅,by simp,?_⟩⟩
  intro a q c f
  have x := (f.bounded c (by decide) n (by decide : 0 < (1:ℕ))).1
  exact (lt_irrefl _ x).elim

def LowState (k n L : ℕ) (a q : ℕ → ℕ) :=
  Mild k n L a q ∧ ∀ i < L,(a i*q i^2)^k ≤ n^(4*k+2)

theorem small_states (p : 0 < k) (z : ℕ) : Covers (LowState k) z := by
  obtain ⟨L,l,E,r,w⟩ := cover_test p 0 z
  refine ⟨L,l,E,r,?_⟩
  filter_upwards [w,eventually_gt_atTop 1] with n g h
  intro a q v
  refine g a q ⟨v.chain,⟨v.test.1,?_⟩,v.skip⟩
  intro i j
  refine ⟨0,le_rfl,?_⟩
  by_contra e
  have f : Strip k n (a i) (q i) := ⟨v.test.1 i j,e⟩
  exact (f.sizes p h (v.chain.1 i j.le).2.2.2.2.2.2.2).2.1.not_ge (v.test.2 i j)

#print axioms Band.bounded
#print axioms only_hard
#print axioms LowState
#print axioms small_states
end
end SigmaCrest
