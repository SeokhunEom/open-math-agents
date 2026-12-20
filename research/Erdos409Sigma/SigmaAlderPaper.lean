import SigmaHollyListPaper
import SigmaRowanPaper

/-! Two bounded-gap tests for hitting prime chains and a strip reduction. -/

/-! A bound on the state relative to its base and any two later bases pays for both selected positions. -/

namespace SigmaAlder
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
open SigmaHolly (Ratio)
open SigmaRowan (as_run triple)
open SigmaSieve (Chain)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCofactor (Marked RareList)
variable {k t : ℕ} {A Q : ℕ → ℕ → ℕ}
variable {z H : ℕ}

def Good (D n : ℕ) (a q : ℕ → ℕ) (i j t : ℕ) : Prop :=
  (a i*q i^2)^D*n≤(n*q i*(q j*q t))^D

def Free (D : ℕ) (u : Ultrafilter ℕ) (N τ a q : ℕ → ℕ) (i : ℕ) :=
  ∀ j t,∀ᶠ n in u,Good D (N n) (view τ a n) (view τ q n) i (i+j+1) (i+t+1)

lemma rows (w : Paths u N (view τ q) (view τ a)) (e : Free D u N τ a q j)
    (g : Fin 2 → ℕ) :
    ∀ᶠ n in u,Row g D (N n) (view τ (late τ q j) n) (view τ (late τ a j) n) := by
  filter_upwards [w.top.eventually (eventually_ge_atTop 256),
    (late_paths w j).run (univ.sup g+1),e (g 0) (g 1)] with n t y x
  have v := chain_run (Nat.succ_pos _) t y
  have hi (j : Fin 2) := Nat.lt_succ_of_le (le_sup (f:=g) (mem_univ j))
  refine ⟨v.init,fun k => v.row (g k) (hi k),?_⟩
  rw [Fin.prod_univ_two,late_view,late_view]
  simpa only [Good,initial,shift,add_zero,←Nat.add_assoc] using x

#print axioms Good
#print axioms Free
#print axioms rows
end
end SigmaAlder

/-! The exact rank stays at most two on any later window following such an anchor. -/

namespace SigmaAlder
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
open SigmaHolly (Ratio)
open SigmaRowan (as_run triple)
open SigmaSieve (Chain)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCofactor (Marked RareList)
variable {k t : ℕ} {A Q : ℕ → ℕ → ℕ}
variable {z H : ℕ}

lemma after (e : Paths u N (view τ q) (view τ a))
    (v : 0< D) (i : j≤ h)
    (b : Broad u N (State τ a q j))
    (w : Free D u N τ a q j) :
    Bound u N τ (late τ a h) (late τ q h) 2 := by
  intro r s a₀
  have z := late_paths e j
  have b₁ : Broad u N (start (view τ (late τ q j)) (view τ (late τ a j))) := b
  have f := rows e w
  have t : Small u N plain plain := SigmaLookup.table u N plain (fun _ _ => ())
  let g : Fin (2+1) ≃ Option (Fin 2) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine SigmaMaple.rank (r:=h+r) z b₁ t (by decide : 0<2) v (fun l _ _ => f l) _ ?_ (a₀.comp g g.injective)
  intro k
  apply IntermediateField.le_acl
  apply IntermediateField.subset_adjoin
  change liftQ u (raw r τ (late τ a h) (late τ q h) (s (g k)))∈_
  rcases s (g k) with ⟨l,_|_⟩
  · refine .inl ⟨h-j+l.val,show h-j+l.val< h+r by omega,?_⟩
    apply congrArg (liftQ u)
    funext n
    exact congrArg Nat.cast (link i q τ n l.val).symm
  refine .inr ⟨h-j+l.val,show h-j+l.val< h+r by omega,?_⟩
  apply congrArg (liftQ u)
  funext n
  exact congrArg Nat.cast (link i a τ n l.val).symm

#print axioms after
end
end SigmaAlder

/-! On a window satisfying the new tests, three dependent pairs contradict broadness. -/

namespace SigmaAlder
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
open SigmaHolly (Ratio)
open SigmaRowan (as_run triple)
open SigmaSieve (Chain)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCofactor (Marked RareList)
variable {k t : ℕ} {A Q : ℕ → ℕ → ℕ}
variable {z H : ℕ}

lemma avoid (w : Paths u N Q A) (p : 0< k)
    (e : ∀ᶠ n in u,∀ i≤6,Ratio k (N n) (A n i) (Q n i))
    (b : ∀ j≤2,Broad u N (SigmaCofactor.start Q A j))
    (m : ∀ j≤2,Marked u N (atIndex Q j) (atIndex A j) ((768*k)*2)) : False := by
  obtain ⟨n,D,t,f,g⟩ := SigmaCofactor.triple_list m
  obtain ⟨L,v⟩ := eventually_atTop.mp ((SigmaHolly.ratio_lists k n p).and t)
  choose! J E j a r using
    fun s (l : L≤ s) => (v s l).1 (D s) (v s l).2 (f s)
  have h : ∀ᶠ s in atTop,(J s).card^48≤ s^47 := eventually_atTop.mpr ⟨L,j⟩
  have z : ∀ᶠ s in atTop,(E s).card^(64*k-1+1)≤ s^(64*k-1) := by
    rw [show 64*k-1+1=64*k by omega]
    exact eventually_atTop.mpr ⟨L,a⟩
  have u₀ := eventually_all.mpr (fun i : Fin 3 =>
    (b i (by omega) 47 _ h).and (b i (by omega) _ _ z))
  obtain ⟨i,o,y,c,l,d⟩ :=
    (g.and ((w.top.eventually (eventually_ge_atTop L)).and
      ((w.run 6).and (e.and u₀)))).exists
  have s : SigmaAtlas.Residues (Q i) :=
    ⟨(c.1 1 (by decide)).2.2.2.2.1,(c.1 2 (by decide)).2.2.2.2.1⟩
  obtain ⟨q,t₀,y₀⟩ := r _ y _ _ (as_run c) s o l
  exact y₀.elim (d ⟨q,by omega⟩).1 (d ⟨q,by omega⟩).2

#print axioms avoid
end
end SigmaAlder

/-! A single run of seven small ratios forces rank two somewhere within its first three sites. -/

namespace SigmaAlder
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
open SigmaHolly (Ratio)
open SigmaRowan (as_run triple)
open SigmaSieve (Chain)
open SigmaTables (atIndex)
open SigmaGenericPair (pair)
open SigmaCofactor (Marked RareList)
variable {k t : ℕ} {A Q : ℕ → ℕ → ℕ}
variable {z H : ℕ}

def Seven (k n : ℕ) (a q : ℕ → ℕ) (i : ℕ) :=
  ∀ j≤6,Ratio k n (a (i+j)) (q (i+j))

def Visible (k : ℕ) (u : Ultrafilter ℕ) (N τ a q : ℕ → ℕ) (i : ℕ) :=
  ∀ᶠ n in u,Seven k (N n) (view τ a n) (view τ q n) i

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

lemma extend (e : Rich d l τ a q 3 (i+j)) (v : j≤ h) :
    Rich d l τ a q (h+3) i := by
  obtain ⟨s,y⟩ := e
  refine ⟨fun z => (⟨j+(s z).1.val,by omega⟩,(s z).2),?_⟩
  convert! y using 1
  funext z
  simp only [Function.comp_apply,read, Nat.add_assoc]

#print axioms Seven
#print axioms Visible
#print axioms local_rank
#print axioms extend
end
end SigmaAlder

/-! A stable family of broad paths cannot have both a near starting anchor and recurrent seven-site windows. -/

namespace SigmaAlder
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
open SigmaHolly (Ratio)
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
    simpa only [Seven,shift,Nat.add_assoc] using u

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
end SigmaAlder

/-! Use separate bounded-gap conditions for the anchor and the seven successive inputs. -/

namespace SigmaAlder
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHolly (Ratio)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}

def Anchor (D n L : ℕ) (a q : ℕ → ℕ) (i : ℕ) :=
  ∀ j t,i< j → i< t → j< L → t< L → Good D n a q i j t

def Often (k D h H n L : ℕ) (a q : ℕ → ℕ) :=
  (∀ i,i+h< L → ∃ j≤ h,Anchor D n L a q (i+j)) ∧
    (∀ i,i+H+6< L → ∃ j≤ H,Seven k n a q (i+j))

lemma fixed {P : ℕ → ℕ → Prop} (e : ∀ᶠ n in u,∃ j≤ h,P n j) :
    ∃ j≤ h,∀ᶠ n in u,P n j := by
  by_contra! no
  have b (j : Fin (h+1)) : ∀ᶠ n in u,¬P n j.val := by
    exact no j (Nat.le_of_lt_succ j.isLt)
  obtain ⟨_,⟨i,l,t⟩,r⟩ := (e.and (eventually_all.mpr b)).exists
  exact r ⟨i,by omega⟩ t

lemma long (w : (u : Filter ℕ)≤ avoiding P N B A Q) (i : ℕ) :
    ∀ᶠ n in u,pos n+i< B (level n) := by
  exact w ⟨i,_,rare_empty,fun _ _ b _ => b⟩

#print axioms Anchor
#print axioms Often
#print axioms fixed
#print axioms long
end
end SigmaAlder

/-! The two tests at bounded gaps give a short list of states, with no input equations required. -/

namespace SigmaAlder
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHolly (Ratio)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}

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
  refine ⟨i+H+6,_,rare_empty,?_⟩
  intro n _ y t
  obtain ⟨j,b,e⟩ := t.test.2 (pos n+i) (by omega)
  refine ⟨j,b,?_⟩
  rw [read_sample,read_sample]
  simpa only [Seven,shift,Nat.add_assoc,Function.comp_apply] using e

theorem cover (p : 0< k) (v : 0< D) (h H z : ℕ) :
    Covers (Often k D h H) z := by
  by_contra f
  obtain ⟨N,B,A,Q,r⟩ := select (Often k D h H)
  exact impossible (stable r f) (by simp [advance,level]) v p (fun _ y => source y)

#print axioms source
#print axioms cover
end
end SigmaAlder

/-! An explicit upper test on one cofactor and the ninth-power test on two other sites supply the anchor inequality. -/

namespace SigmaAlder
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHolly (Ratio)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}

def Strong (k n a q : ℕ) := (a^10)^k≤ n^(12*k+1)*(q^8)^k

lemma test {a q n : ℕ} (e : Ratio k n a q) :
    (a*q^2)^(9*k)≤ n^(8*k-1)*q^(28*k) := by
  rw [pow_mul,mul_pow,mul_pow]
  apply (Nat.mul_le_mul_right _ e).trans
  simp only [←pow_mul]
  exact le_of_eq (by rw [mul_assoc,←pow_add,show 10*k+2*9*k=28*k by omega])

lemma Strong.test {a q n : ℕ} (e : Strong k n a q) :
    (a*q^2)^(10*k)≤ n^(12*k+1)*q^(28*k) := by
  rw [pow_mul,mul_pow,mul_pow]
  apply (Nat.mul_le_mul_right _ e).trans
  simp only [←pow_mul]
  exact le_of_eq (by rw [mul_assoc,←pow_add,show 8*k+2*10*k=28*k by omega])

lemma mass {x n q r s : ℕ} (p : 0< k)
    (i : x^(10*k)≤ n^(12*k+1)*q^(28*k))
    (j : x^(9*k)≤ n^(8*k-1)*r^(28*k))
    (t : x^(9*k)≤ n^(8*k-1)*s^(28*k)) :
    x^(28*k)*n ≤ (n*q*(r*s))^(28*k) := by
  calc
    _ = x^(10*k)*x^(9*k)*x^(9*k)*n := by
      rw [←pow_add,←pow_add,show 10*k+9*k+9*k=28*k by omega]
    _ ≤ n^(12*k+1)*q^(28*k)*(n^(8*k-1)*r^(28*k))*(n^(8*k-1)*s^(28*k))*n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul i j) t)
    _ = (n^(12*k+1)*n^(8*k-1)*n^(8*k-1)*n)*(q*(r*s))^(28*k) := by
      simp only [mul_pow]
      ring
    _ = _ := by
      rw [←pow_add,←pow_add,←pow_succ,show 12*k+1+(8*k-1)+(8*k-1)+1=28*k by omega,
        ←mul_pow,←mul_assoc]

#print axioms Strong
#print axioms test
#print axioms Strong.test
#print axioms mass
end
end SigmaAlder

/-! All ninth-power inputs together with a recurring stronger test give a common list of states and difference pairs. -/

namespace SigmaAlder
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHolly (Ratio)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}

def Mild (k n L : ℕ) (a q : ℕ → ℕ) := ∀ i< L,Ratio k n (a i) (q i)

def Repeated (k h n L : ℕ) (a q : ℕ → ℕ) :=
  ∀ i,i+h< L → ∃ j≤ h,Strong k n (a (i+j)) (q (i+j))

def Uneven (k h n L : ℕ) (a q : ℕ → ℕ) :=
  Mild k n L a q ∧ Repeated k h n L a q

lemma sufficient {n : ℕ} (p : 0< k) (e : Chain n L a q) (x : Uneven k h n L a q) :
    Often k (28*k) h 0 n L a q := by
  constructor
  · intro i j
    obtain ⟨b,l,w⟩ := x.2 i j
    refine ⟨b,l,?_⟩
    intro r s v t u y
    have f := SigmaRowan.as_run e
    apply mass p w.test
    · exact (Nat.pow_le_pow_left (f.grows v u.le).le _).trans (test (x.1 r u))
    · exact (Nat.pow_le_pow_left (f.grows t y.le).le _).trans (test (x.1 s y))
  intro i j
  exact ⟨0,le_rfl,fun r l => x.1 _ (by omega)⟩

theorem uneven (p : 0< k) (h z : ℕ) : Covers (Uneven k h) z := by
  obtain ⟨L,l,E,r,w⟩ := cover p (show 0<28*k by omega) h 0 z
  refine ⟨L,l,E,r,?_⟩
  filter_upwards [w] with n g
  exact fun a q t => g a q ⟨t.chain,sufficient p t.chain t.test,t.skip⟩

theorem differences (p : 0< k) (h z : ℕ) :
    ∃ L d T : ℕ,z< L ∧ 0< d ∧ ∀ N≥ T,∃ S : Finset (ℤ × ℤ),S.card^(d+1)≤ N^d ∧
      ∀ a q,Chain N L a q → Uneven k h N L a q →
        ∃ i< L,((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i)∈S :=
  (uneven p h z).differences

#print axioms Mild
#print axioms Repeated
#print axioms Uneven
#print axioms sufficient
#print axioms uneven
#print axioms differences
end
end SigmaAlder

/-! When only the stronger test fails, both the state and its base are confined to explicit intervals. -/

namespace SigmaAlder
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHolly (Ratio)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}

def Strip (k n a q : ℕ) :=
  Ratio k n a q ∧ ¬Strong k n a q

lemma outside {n a q : ℕ} (e : ¬Strong k n a q) (m : 0< q) :
    n^(12*k+1)*q^(28*k)<(a*q^2)^(10*k) := by
  have j : n^(12*k+1)*(q^8)^k<(a^10)^k := lt_of_not_ge e
  have t := Nat.mul_lt_mul_of_pos_right j (pow_pos (pow_pos m (2:ℕ)) (10*k))
  rw [mul_pow,←pow_mul q 2 (10*k)]
  rw [←pow_mul a 10 k,mul_assoc,←pow_mul q 8 k,←pow_mul q 2 (10*k),←pow_add,
    show 8*k+2*(10*k)=28*k by omega] at t
  exact t

lemma window {n x y : ℕ} (p : 0< k) (m : 0< n) (c : x≤ n^5)
    (l : x^(9*k)≤ n^(8*k-1)*y^(28*k))
    (u : n^(12*k+1)*y^(28*k)< x^(10*k)) :
    n^(4*k+2)< x^k ∧ n^(28*k+19)< y^(28*k) ∧ y^(28*k)< n^(38*k-1) := by
  have g : n^(4*k+2)< x^k := by
    by_contra! f
    apply u.not_ge
    rw [show 10*k=9*k+k by omega,pow_add]
    apply (Nat.mul_le_mul l f).trans
    rw [mul_right_comm,←pow_add,show 8*k-1+(4*k+2)=12*k+1 by omega]
  refine ⟨g,?_,?_⟩
  · have w := (Nat.pow_lt_pow_left g (by decide : (9:ℕ)≠0))
    rw [←pow_mul,←pow_mul,mul_comm k 9,
      show (4*k+2)*9=8*k-1+(28*k+19) by omega,pow_add] at w
    exact lt_of_mul_lt_mul_left (w.trans_le l) (by positivity)
  · have w := u.trans_le (Nat.pow_le_pow_left c _)
    rw [←pow_mul,show 5*(10*k)=12*k+1+(38*k-1) by omega,pow_add n (12*k+1)] at w
    exact lt_of_mul_lt_mul_left w (by positivity)

lemma Strip.bounds {n a q : ℕ} (e : Strip k n a q) (p : 0< k) (m : 0< n)
    (r : 0< q) (c : a*q^2≤ n^5) :
    n^(4*k+2)<(a*q^2)^k ∧ n^(28*k+19)< q^(28*k) ∧ q^(28*k)< n^(38*k-1) :=
  window p m c (test e.1) (outside e.2 r)

#print axioms Strip
#print axioms outside
#print axioms window
#print axioms Strip.bounds
end
end SigmaAlder

/-! The same tests give short lists of three consecutive minima, exempting the last two states. -/

namespace SigmaAlder
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHolly (Ratio)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}

theorem minima (p : 0< k) (h : ℕ) :
    ∃ L d T : ℕ,2≤ L ∧ 0< d ∧ ∀ N≥ T,∃ S : Finset (ℕ × ℕ × ℕ),
      S.card^(d+1)≤ N^d ∧ ∀ a q,Chain N L a q →
      Uneven k h N (L-1) a q →
      ∃ i,i+2≤ L ∧ (min (q i) (a i),min (q (i+1)) (a (i+1)),min (q (i+2)) (a (i+2)))∈S := by
  obtain ⟨L,d,T,t,w,f⟩ := (uneven p h 0).minima
  refine ⟨L+1,d,T,by omega,w,fun N n => ?_⟩
  obtain ⟨S,b,r⟩ := f N n
  refine ⟨S,b,fun a q s y => ?_⟩
  obtain ⟨i,g,l⟩ := r _ _ s y
  exact ⟨i,by omega,l⟩

#print axioms minima
end
end SigmaAlder

/-! Two short lists can be combined if the second test applies on a subinterval. -/

namespace SigmaAlder
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHolly (Ratio)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}
open SigmaRowan (Restricted include_all)
open SigmaOak (High Hit)
variable {P₁ P₂ : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop} {α β : ℕ}

def Works (P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop) (L : ℕ) : Prop :=
  ∃ d T : ℕ,0< L ∧ 0< d ∧ ∀ N≥ T,∃ S : Finset (ℤ × ℤ),S.card^(d+1)≤ N^d ∧
    ∀ a q,Chain N L a q → P N L a q →
      ∃ i< L,((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i)∈S

lemma combine (r₁ : Works P₁ L) (r₂ : Works P₂ M)
    (branch : ∀ n a q,P n L a q → P₁ n L a q ∨ ∃ i,i+M≤ L ∧ P₂ n M (shift a i) (shift q i)) :
    Works P L := by
  obtain ⟨d,T,m,g,y⟩ := r₁
  obtain ⟨e,B,_,_,f⟩ := r₂
  choose! S r s using y
  choose! U u v using f
  have i : RareList S := ⟨d,eventually_atTop.mpr ⟨T,r⟩⟩
  have j : RareList U := ⟨e,eventually_atTop.mpr ⟨B,u⟩⟩
  obtain ⟨V,⟨w,b⟩,a₀,b₀⟩ := SigmaSpruce.both i j
  obtain ⟨F,o⟩ := eventually_atTop.mp b
  refine ⟨w+1,max (max T B) (max F 1),m,by omega,fun N n => ⟨V N,?_,?_⟩⟩
  · exact SigmaPrefixList.relax (m:=w+1) (k:=w+1+1) (by omega) (by omega)
      (o N (by omega)) (by omega)
  intro a q c y₀
  rcases branch N a q y₀ with l | ⟨i,o,i'⟩
  · obtain ⟨i,o,i'⟩ := s N (by omega) a q c l
    exact ⟨i,o,a₀ N i'⟩
  obtain ⟨x,u',w'⟩ := v N (by omega) _ _ (SigmaKey.cut c o) i'
  refine ⟨i+x,by omega,b₀ N ?_⟩
  simpa only [shift,←Nat.add_assoc] using w'

#print axioms Works
#print axioms combine
end
end SigmaAlder

/-! Long stretches passing the ninth-power test reduce to a strip of possible sizes. -/

namespace SigmaAlder
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHolly (Ratio)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}
open SigmaRowan (Restricted include_all)
open SigmaOak (High Hit)
variable {P₁ P₂ : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop} {α β : ℕ}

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

#print axioms Band
#print axioms divide
#print axioms band_iff
end
end SigmaAlder

/-! Reduction to the strip and to recurrent violations on chains with large products. -/

namespace SigmaAlder
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHolly (Ratio)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}
open SigmaRowan (Restricted include_all)
open SigmaOak (High Hit)
variable {P₁ P₂ : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop} {α β : ℕ}

def Hard (α β k h n L : ℕ) (a q : ℕ → ℕ) :=
  High α β n L a ∧ ∀ i,i+h≤ L → ∃ j< h,¬Ratio k n (a (i+j)) (q (i+j))

lemma split {n : ℕ} (r : High α β n L a) :
    Hard α β k M n L a q ∨ ∃ i,i+M≤ L ∧ Mild k n M (shift a i) (shift q i) := by
  by_cases w : ∀ i,i+M≤ L → ∃ j< M,¬Ratio k n (a (i+j)) (q (i+j))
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

#print axioms Hard
#print axioms split
#print axioms reduction
end
end SigmaAlder

/-! The two primes and the square of the base are separated throughout the strip. -/

namespace SigmaAlder
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHolly (Ratio)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}
open SigmaRowan (Restricted include_all)
open SigmaOak (High Hit)
variable {P₁ P₂ : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop} {α β : ℕ}

lemma Strip.gaps {n a q : ℕ} (r : Strip k n a q) (p : 0< k) (f : n≤ q) :
    n^(20*k+1)< a^(10*k) ∧ n*a^(9*k)≤ q^(18*k) := by
  constructor
  · have y : n^(12*k+1)*(q^8)^k < (a^10)^k := lt_of_not_ge r.2
    rw [←pow_mul,←pow_mul] at y
    apply lt_of_le_of_lt _ y
    rw [show 20*k+1=12*k+1+8*k by omega,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f _)
  have y : (a^9)^k≤ n^(8*k-1)*(q^10)^k := r.1
  rw [←pow_mul,←pow_mul] at y
  apply (Nat.mul_le_mul_left n y).trans
  rw [←mul_assoc,←pow_succ',show 8*k-1+1=8*k by omega,show 18*k=8*k+10*k by omega,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left f _)

lemma Strip.far {n a q : ℕ} (r : Strip k n a q) (p : 0< k) (e : 1< n) (f : n≤ q) :
    n^2< a ∧ a< q^2 := by
  obtain ⟨l,w⟩ := r.gaps p f
  constructor
  · by_contra! h
    apply l.not_ge
    refine (Nat.pow_le_pow_left h _).trans ?_
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  by_contra! g
  have i := Nat.pow_le_pow_left g (9*k)
  rw [←pow_mul,show 2*(9*k)=18*k by omega] at i
  have v := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right e
    (show 0< a^(9*k) from (pow_pos (show 0< q by omega) (18*k)).trans_le i)) w
  rw [one_mul] at v
  exact v.not_ge i

#print axioms Strip.gaps
#print axioms Strip.far
end
end SigmaAlder

/-! All the residual strip inputs have large states and separated prime sizes. -/

namespace SigmaAlder
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaCofactor (RareList rare_empty)
open SigmaTables (Broad)
open SigmaChord (view shift advance sample level pos read_sample)
open SigmaPine (State)
open SigmaHolly (Ratio)
open SigmaRowan (Miss Represents avoiding Covers select stable)
variable {k L M h : ℕ} {E : ℕ → Finset ℕ}
variable {A Q : ℕ → ℕ → ℕ} {a q N B : ℕ → ℕ} {u : Ultrafilter ℕ}
variable {P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {D H z i j t : ℕ}
open SigmaRowan (Restricted include_all)
open SigmaOak (High Hit)
variable {P₁ P₂ : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop} {α β : ℕ}

theorem Band.bounded {n : ℕ} (f : Band k n L a q) (c : Chain n L a q)
    (p : 0< k) (v : 1< n) (j : i< L) :
    2< k ∧ n^2< a i ∧ a i<(q i)^2 ∧ n^(4*k+2)<(a i*(q i)^2)^k ∧
    n^(28*k+19)<(q i)^(28*k) ∧ (q i)^(28*k)< n^(38*k-1) := by
  obtain ⟨_,_,_,_,_,_,u,b⟩ := c.1 i j.le
  obtain ⟨e,r⟩ := (f i j).far p v u.le
  obtain ⟨g,t,w⟩ := (f i j).bounds p (by omega) (by omega) b
  refine ⟨?_,e,r,g,t,w⟩
  by_contra! h
  exact g.not_ge ((Nat.pow_le_pow_left b _).trans (by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)))

#print axioms Band.bounded
end
end SigmaAlder
