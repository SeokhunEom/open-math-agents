import SigmaDenseAll

/-! Finite constellations on a common fibre avoiding prescribed algebraic dependencies. -/

namespace SigmaCopies
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaDense SigmaGenericPair SigmaLookup
open Module KaehlerDifferential

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X Y : Set ℕ}
variable {k m C : ℕ} {q a r b : ℕ → ℕ}

variable {E F : Finset (Family (Unit ⊕ Fin k))}

abbrev Tuple (k : ℕ) := ℕ × (Fin k → ℕ)

def Block (N q a : ℕ → ℕ) (X : Set ℕ) (E : Finset (Family (Unit ⊕ Fin k))) (z : Tuple k) :=
  z.1∈X ∧ ∀ j, z.2 j∈X ∧ N (z.2 j)=N z.1 ∧ q (z.2 j)=q z.1 ∧
    ¬hit E (a (z.2 j)) (SigmaSieve.prior (fun _ : Unit => q z.1) (a ∘ z.2) j)

lemma Block.mono {z : Tuple k} (b : Block N q a X E z) (x : X ⊆ Y) (e : F ⊆ E) :
    Block N q a Y F z := by
  refine ⟨x b.1,fun j => ⟨x (b.2 j).1,(b.2 j).2.1,(b.2 j).2.2.1,?_⟩⟩
  rintro ⟨P,hp,h⟩
  exact (b.2 j).2.2.2 ⟨P,e hp,h⟩

lemma block (d : Rich u N q a) (hx : X∈u) (E : Finset (Family (Unit ⊕ Fin k))) :
    ∃ z : Tuple k, Block N q a X E z := by
  obtain ⟨m,w,T,t,h,l,p⟩ := d X hx (SigmaSieve.weight E)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt t)
  have hT : SigmaSieve.weight E < (T.image a).card := by rw [Finset.card_image_iff.mpr p];exact t
  obtain ⟨f,hf⟩ := SigmaSieve.select (fun _ : Unit => q i) E hT
  choose g hg ag using fun j => Finset.mem_image.mp (hf j).1
  have e : a ∘ g=f := funext ag
  refine ⟨(i,g),(h i hi).1,fun j => ⟨(h _ (hg j)).1,(h _ (hg j)).2.trans (h _ hi).2.symm,
    (l _ (hg j)).trans (l _ hi).symm,?_⟩⟩
  change ¬hit E ((a ∘ g) j) (SigmaSieve.prior (fun _ : Unit => q i) (a ∘ g) j)
  rw [e]
  exact (hf j).2

#print axioms Block.mono
#print axioms block
end
end SigmaCopies

/-! A common refinement preserving the original ultrafilter on every projection. -/

namespace SigmaCopies
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaDense SigmaGenericPair SigmaLookup
open Module KaehlerDifferential

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X Y : Set ℕ}
variable {k m C : ℕ} {q a r b : ℕ → ℕ}

variable {E F : Finset (Family (Unit ⊕ Fin k))}

def chooseFilter (u : Ultrafilter ℕ) (N q a : ℕ → ℕ) (t : ℕ → Tuple k) : Filter ℕ where
  sets := {Y | ∃ X∈u, ∃ E, ∀ i, Block N q a X E (t i) → i∈Y}
  univ_sets := ⟨Set.univ,Filter.univ_mem,∅,fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro A B ⟨X,hx,E,h⟩ s
    exact ⟨X,hx,E,fun i b => s (h i b)⟩
  inter_sets := by
    rintro A B ⟨X,hx,E,h⟩ ⟨Y,hy,F,l⟩
    refine ⟨X ∩ Y,inter_mem hx hy,E ∪ F,fun i b => ⟨?_,?_⟩⟩
    · exact h i (b.mono Set.inter_subset_left Finset.subset_union_left)
    exact l i (b.mono Set.inter_subset_right Finset.subset_union_right)

theorem chooseBlocks (d : Rich u N q a) (k : ℕ) :
    ∃ (v : Ultrafilter ℕ) (t : ℕ → Tuple k),∀ X∈u,∀ E,∀ᶠ i in v,Block N q a X E (t i) := by
  obtain ⟨t,ht⟩ := exists_surjective_nat (Tuple k)
  have : (chooseFilter u N q a t).NeBot := by
    rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    rintro ⟨X,hx,E,h⟩
    obtain ⟨z,hz⟩ := block d hx E
    obtain ⟨i,rfl⟩ := ht z
    exact h i hz
  exact ⟨Ultrafilter.of (chooseFilter u N q a t),t,fun X hx E =>
    Ultrafilter.of_le _ (show {i | Block N q a X E (t i)} ∈ chooseFilter u N q a t from
      ⟨X,hx,E,fun _ b => b⟩)⟩

#print axioms chooseFilter
#print axioms chooseBlocks
end
end SigmaCopies

/-! Avoiding all active specializations yields algebraically independent variables. -/

namespace SigmaCopies
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaDense SigmaGenericPair SigmaLookup
open Module KaehlerDifferential

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X Y : Set ℕ}
variable {k m C : ℕ} {q a r b : ℕ → ℕ}

variable {E F : Finset (Family (Unit ⊕ Fin k))}

open SigmaDenominators

lemma unbounded (l : Tendsto N u atTop) (p : ∀ᶠ i in u, N i≤ q i) :
    Transcendental ℚ (variableAt u q) := by
  intro e
  let : IsScalarTower ℚ (Base l) (U u) := IsScalarTower.of_algebraMap_eq fun t => by simp
  obtain ⟨c,hc⟩ := base_closed (e.inv.tower_top (Base l))
  exact (large l p).2 (hc ▸ (regular l).algebraMap_mem c)

abbrev axes (u : Ultrafilter ℕ) (q : ℕ → ℕ) (x : Fin k → ℕ → ℕ) :=
  Sum.elim (fun _ : Unit => variableAt u q) (fun j => variableAt u (x j))

theorem free (l : Tendsto N u atTop) (p : ∀ᶠ i in u,N i≤ q i)
    {x : Fin k → ℕ → ℕ} (s : ∀ j,∀ᶠ i in u,N i≤ x j i)
    (d : ∀ j,∀ P : Family (Unit ⊕ Fin k),∀ᶠ i in u,
      ¬cuts P (x j i:ℚ) (fun t => ((SigmaSieve.prior (fun _ : Unit => q i) (fun j => x j i) j t:ℕ):ℚ))) :
    AlgebraicIndependent ℚ (axes u q x) := by
  let v := fun _ : Unit => variableAt u q
  let y := fun j => variableAt u (x j)
  have e : AlgebraicIndependent ℚ v := algebraicIndependent_unique_type_iff.mpr (unbounded l p)
  have b : Submodule.span (U u) (Set.range (dlog ℚ ∘ v)) = dSpan ℚ (Set.range v) := by
    rw [Set.range_comp,span_dlog_eq]
  let φ := RingHom.id (U u)
  have ev : ∀ j, φ (v j)=Z u (fun i (_ : Unit) => q i) j := fun _ => rfl
  have ey : ∀ j, φ (y j)=Z u (fun i j => x j i) j := fun _ => rfl
  have m (j) : D ℚ (U u) (y j) ∉ SigmaSieve.earlier v y j :=
    independent_input φ (y j) (SigmaSieve.prior v y j) (x j)
      (fun i => SigmaSieve.prior (fun _ : Unit => q i) (fun j => x j i) j)
      (ey j) (SigmaSieve.project ev ey j) (d j)
  apply li_dlog_iff.mp
  rw [show dlog ℚ ∘ axes u q x=Sum.elim (dlog ℚ ∘ v) (dlog ℚ ∘ y) by
    funext i;cases i <;> rfl]
  exact SigmaSieve.independent _ (li_dlog_iff.mpr e) b (fun j => (large l (s j)).1) m

#print axioms unbounded
#print axioms free
end
end SigmaCopies

/-! Any fixed number of independent copies over the shared variable. -/

namespace SigmaCopies
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaDense SigmaGenericPair SigmaLookup
open Module KaehlerDifferential

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X Y : Set ℕ}
variable {k m C : ℕ} {q a r b : ℕ → ℕ}

variable {E F : Finset (Family (Unit ⊕ Fin k))}

structure Copies (u : Ultrafilter ℕ) (N q a : ℕ → ℕ) (k : ℕ) where
  v : Ultrafilter ℕ
  f : ℕ → ℕ
  g : Fin k → ℕ → ℕ
  anchor : Tendsto f v u
  proj : ∀ j,Tendsto (g j) v u
  same : ∀ᶠ i in v,∀ j,N (g j i)=N (f i) ∧ q (g j i)=q (f i)
  ind : AlgebraicIndependent ℚ (axes v (q ∘ f) (fun j => a ∘ g j))

theorem copy (l : Tendsto N u atTop) (p : ∀ᶠ i in u,N i≤ q i ∧ N i≤ a i)
    (d : Rich u N q a) (k : ℕ) : Nonempty (Copies u N q a k) := by
  obtain ⟨v,t,h⟩ := chooseBlocks d k
  let f := fun i => (t i).1
  let g := fun j i => (t i).2 j
  have hf : Tendsto f v u := by
    intro X hx
    exact (h X (Ultrafilter.mem_coe.mp hx) ∅).mono fun _ a => a.1
  have hg (j) : Tendsto (g j) v u := by
    intro X hx
    exact (h X (Ultrafilter.mem_coe.mp hx) ∅).mono fun _ a => (a.2 j).1
  have e : ∀ᶠ i in v,∀ j,N (g j i)=N (f i) ∧ q (g j i)=q (f i) :=
    (h Set.univ univ_mem ∅).mono fun _ a j => ⟨(a.2 j).2.1,(a.2 j).2.2.1⟩
  refine ⟨v,f,g,hf,hg,e,free (l.comp hf) ((hf.eventually p).mono fun _ w => w.1) ?_ ?_⟩
  · intro j
    filter_upwards [e,(hg j).eventually p] with i ei si
    exact (ei j).1.ge.trans si.2
  intro j P
  filter_upwards [h Set.univ univ_mem {P}] with i z
  exact fun w => (z.2 j).2.2.2 ⟨P,Finset.mem_singleton_self _,w⟩

#print axioms copy
end
end SigmaCopies

/-! The field embedding induced by each projection on the ultraproduct. -/

namespace SigmaCopies
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaDense SigmaGenericPair SigmaLookup
open Module KaehlerDifferential

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X Y : Set ℕ}
variable {k m C : ℕ} {q a r b : ℕ → ℕ}

variable {E F : Finset (Family (Unit ⊕ Fin k))}
variable {v : Ultrafilter ℕ} {f : ℕ → ℕ}

def sampleMap (f : ℕ → ℕ) : (ℕ → ℚ) →+* (ℕ → ℚ) where
  toFun x := x ∘ f
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def pull (h : Tendsto f v u) : U u →+* U v :=
  RingHom.liftOfSurjective (liftQ u) (fun x => ⟨x.rep,mk_rep x⟩)
    ⟨(liftQ v).comp (sampleMap f),by
      intro x hx
      change liftQ v (x ∘ f)=0
      rw [←map_zero (liftQ v)]
      apply mk_eq_mk.mpr
      change liftQ u x=0 at hx
      rw [←map_zero (liftQ u)] at hx
      exact h.eventually (mk_eq_mk.mp hx)⟩

theorem pull_mk (h : Tendsto f v u) (w : ℕ → ℚ) :
    pull h (liftQ u w)=liftQ v (w ∘ f) := by
  unfold pull
  erw [RingHom.liftOfSurjective_comp_apply]
  rfl

theorem pull_at (h : Tendsto f v u) (a : ℕ → ℕ) :
    pull h (variableAt u a)=variableAt v (a ∘ f) :=
  pull_mk h _

lemma Copies.shared (d : Copies u N q a k) (j : Fin k) :
    pull (d.proj j) (variableAt u q)=variableAt d.v (q ∘ d.f) := by
  rw [pull_at]
  exact mk_eq_mk.mpr (d.same.mono fun i hi => congrArg Nat.cast (hi j).2)

#print axioms pull
#print axioms pull_mk
#print axioms pull_at
#print axioms Copies.shared
end
end SigmaCopies
