import SigmaMaplePaper
import SigmaFirPaper

/-! Rank loss on stable families with delayed observations. -/

/-! Record exact rank bounds and independence over subpower tables separately. -/

namespace SigmaPine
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

def Rich (d : ℕ) (l : Tendsto N u atTop) (τ a q : ℕ → ℕ) (m i : ℕ) :=
  ∃ s : Fin d → Index m,AlgebraicIndependent (Tables l) (move u τ (raw m τ a q) i ∘ s)

lemma Rich.extend (e : Rich d l τ a q m i) (h : m≤ r) : Rich d l τ a q r i := by
  obtain ⟨s,v⟩ := e
  exact ⟨fun j => ((s j).1.castLE h,(s j).2),v⟩

def Bound (u : Ultrafilter ℕ) (N τ a q : ℕ → ℕ) (d : ℕ) :=
  ∀ (r : ℕ) (s : Option (Fin d) → Index r),
    ¬AlgebraicIndependent (exactAt u N) (liftQ u ∘ raw r τ a q ∘ s)

#print axioms Rich.extend
end
end SigmaPine

/-! An exact bound in every refinement gives one lower-rank window for subpower tables. -/

namespace SigmaPine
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

theorem patterns (b : SigmaChord.Stable τ F) (c : ∀ n,N (τ n)=N n) (w : (u : Filter ℕ)≤ F)
    (h : ∀ v : Ultrafilter ℕ,(v : Filter ℕ)≤ F → Bound v N τ a q d)
    (e : ∀ v : Ultrafilter ℕ,(v : Filter ℕ)≤ F → Paths v N (view τ q) (view τ a))
    (rich : ∀ v : Ultrafilter ℕ,∀ h : (v : Filter ℕ)≤ F,∀ i,Rich d (e v h).top τ a q m i) :
    SigmaBirch.Types (constants (e u w).top) (SigmaBirch.col u (sequence τ a))
      (SigmaBirch.col u (sequence τ q)) := by
  apply SigmaBirch.types
  intro r
  let k := r+m
  let l := (e u w).top
  let z := move u τ (raw k τ a q)
  have t : ∃ p : Rule d (Tables l),p≠0 ∧ ∀ i (s : Option (Fin d) → Index k),
      aeval (z i ∘ s) p=0 :=
    all_shifts (x:=raw k τ a q) b c w l (fun v p => h v p k)
  obtain ⟨p,y,f⟩ := t
  have g (i) : ∃ t : Label (Index k) p,Realizes (z i) t := by
    obtain ⟨s,h⟩ := (rich u w i).extend (show m≤ k by unfold k;omega)
    exact classify y h (f i)
  choose tag ht using g
  refine ⟨Label (Index k) p,inferInstance,tag,?_⟩
  intro i j h
  obtain ⟨G,y,d⟩ := relates (ht i) (show Realizes (z j) (tag i) by rw [h];exact ht j)
  refine ⟨G,fun _ s => y _ s.2,?_⟩
  intro n g
  let t : Fin k := ⟨n,by unfold k;omega⟩
  have a₀ := d (t,true)
  have q₀ := d (t,false)
  unfold z at a₀ q₀
  rw [read,read] at a₀ q₀
  exact ⟨a₀,q₀⟩

theorem drop (b : SigmaChord.Stable τ F) (c : ∀ n,N (τ n)=N n)
    (h : ∀ v : Ultrafilter ℕ,(v : Filter ℕ)≤ F → Bound v N τ a q d)
    (e : ∀ v : Ultrafilter ℕ,(v : Filter ℕ)≤ F → Paths v N (view τ q) (view τ a))
    (m : ℕ) :
    ∃ v : Ultrafilter ℕ,∃ h : (v : Filter ℕ)≤ F,∃ i,¬Rich d (e v h).top τ a q m i := by
  by_contra! z
  have := b.1
  let u := Ultrafilter.of F
  have w : (u : Filter ℕ)≤ F := Ultrafilter.of_le F
  have y : SigmaBirch.Run u N (sequence τ a) (sequence τ q) := (e u w).run
  exact SigmaBirch.obstruction y (e u w).top (patterns b c w h e z)

#print axioms patterns
#print axioms drop
end
end SigmaPine

/-! One low state relative to its own base pays for arbitrary later input choices. -/

namespace SigmaPine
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

def Light (d D n : ℕ) (a q : ℕ → ℕ) (i : ℕ) :=
  (a i*q i^2)^D*n ≤ (n*q i*n^d)^D

lemma rows {A Q : ℕ → ℕ → ℕ} (e : Paths u N Q A)
    (t : ∀ᶠ n in u,Light d D (N n) (A n) (Q n) 0)
    (h : Fin d → ℕ) :
    ∀ᶠ n in u,Row h D (N n) (Q n) (A n) := by
  filter_upwards [e.top.eventually (eventually_ge_atTop 256),e.run (univ.sup h+1),t] with n k y p
  have v := chain_run (Nat.succ_pos _) k y
  have c := fun j => v.row (h j) (Nat.lt_succ_of_le (le_sup (f:=h) (mem_univ j)))
  refine ⟨v.init,c,p.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ?_) _)⟩
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    (prod_le_prod (s:=univ) (fun (j : Fin d) _ => (c j).high.le))

#print axioms rows
end
end SigmaPine

/-! A fixed delay preserves chain paths and shifts all raw observations by that delay. -/

namespace SigmaPine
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

def late (τ a : ℕ → ℕ) (j n : ℕ) := a (τ^[j] n)

lemma late_view (τ a : ℕ → ℕ) (j n : ℕ) :
    view τ (late τ a j) n=shift (view τ a n) j := by
  funext i
  simp only [shift,view,late,Function.iterate_add_apply]

lemma late_paths (e : Paths u N (view τ q) (view τ a)) (j : ℕ) :
    Paths u N (view τ (late τ q j)) (view τ (late τ a j)) := by
  refine ⟨e.top,fun k => ?_⟩
  filter_upwards [e.run (j+k)] with n z
  rw [late_view,late_view]
  exact SigmaKey.cut z (by omega)

lemma link (t : j≤ h) (a τ : ℕ → ℕ) (n i : ℕ) :
    view τ (late τ a h) n i=view τ (late τ a j) n (h-j+i) := by
  rw [late_view,late_view,shift,shift]
  congr 1
  omega

#print axioms late_view
#print axioms late_paths
#print axioms link
end
end SigmaPine

/-! An earlier favorable state controls the exact rank in every finite part of the tail. -/

namespace SigmaPine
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

def State (τ a q : ℕ → ℕ) (i n : ℕ) :=
  view τ a n i * view τ q n i^2

lemma after (e : Paths u N (view τ q) (view τ a))
    (p : 0< d) (v : 0< D) (i : j≤ h)
    (b : Broad u N (State τ a q j))
    (w : ∀ᶠ n in u,Light d D (N n) (view τ a n) (view τ q n) j) :
    Bound u N τ (late τ a h) (late τ q h) d := by
  intro r s a₀
  have z := late_paths e j
  have w₁ : ∀ᶠ n in u,Light d D (N n) (view τ (late τ a j) n) (view τ (late τ q j) n) 0 := by
    filter_upwards [w] with n y
    rw [late_view,late_view]
    exact y
  have b₁ : Broad u N (start (view τ (late τ q j)) (view τ (late τ a j))) := b
  have f := rows z w₁
  have t : Small u N plain plain := SigmaLookup.table u N plain (fun _ _ => ())
  let g : Fin (d+1) ≃ Option (Fin d) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine SigmaMaple.rank (r:=h+r) z b₁ t p v (fun l _ _ => f l) _ ?_ (a₀.comp g g.injective)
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
end SigmaPine

/-! A bounded wait for a favorable state implies a common exact rank bound after that wait. -/

namespace SigmaPine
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

structure Source (u : Ultrafilter ℕ) (N τ a q : ℕ → ℕ) (d D h : ℕ) : Prop where
  paths : Paths u N (view τ q) (view τ a)
  broad : ∀ i,Broad u N (State τ a q i)
  seen : ∀ᶠ n in u,∃ j≤ h,Light d D (N n) (view τ a n) (view τ q n) j

theorem Source.bound (e : Source u N τ a q d D h) (p : 0< d) (v : 0< D) :
    Bound u N τ (late τ a h) (late τ q h) d := by
  by_contra no
  have b (j : Fin (h+1)) : ∀ᶠ n in u,¬Light d D (N n) (view τ a n) (view τ q n) j.val := by
    apply Ultrafilter.eventually_not.mpr
    exact fun w => no (after e.paths p v (Nat.le_of_lt_succ j.isLt) (e.broad j) w)
  obtain ⟨n,⟨j,k,r⟩,f⟩ := (e.seen.and (eventually_all.mpr b)).exists
  exact f ⟨j,Nat.lt_succ_of_le k⟩ r

theorem reduce (b : SigmaChord.Stable τ F) (c : ∀ n,N (τ n)=N n)
    (p : 0< d) (v : 0< D)
    (e : ∀ u : Ultrafilter ℕ,(u : Filter ℕ)≤ F → Source u N τ a q d D h)
    (m : ℕ) :
    ∃ u : Ultrafilter ℕ,∃ y : (u : Filter ℕ)≤ F,∃ i,
      ¬Rich d (e u y).paths.top τ (late τ a h) (late τ q h) m i :=
  drop b c (fun u y => (e u y).bound p v) (fun u y => late_paths (e u y).paths h) m

#print axioms Source.bound
#print axioms reduce
end
end SigmaPine
