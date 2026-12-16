import SigmaStripSelect

/-! An ultrafilter of triples that avoids every finite collection of tests based on the earlier entries. -/

namespace SigmaStrip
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
open SigmaGenericPair (atPoint)
variable {J : Type} {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {X Y : Set ℕ}
variable {e d n m w : ℕ}

variable {s s' : Finset (Probe ℕ)} {r r' : Finset (Probe (ℕ × ℕ))} {z : Three}

lemma Pick.smaller (h : Pick N q a X e s r z) (de : d≤e)
    (b : s' ⊆ s) (c : r' ⊆ r) (i : z.1∈Y) (j : z.2.1∈Y) (k : z.2.2∈Y) :
    Pick N q a Y d s' r' z := by
  obtain ⟨_,_,_,i',j',x,y,m,g,v⟩ := h
  have p : 0 < q z.2.2-q z.1 := Nat.sub_pos_of_lt (x.trans y)
  exact ⟨i,j,k,i',j',x,y,(Nat.pow_le_pow_right p de).trans m,
    fun t ht => g t (b ht),fun t ht => v t (c ht)⟩

def choose (u : Ultrafilter ℕ) (N q a : ℕ → ℕ) (t : ℕ → Three) : Filter ℕ where
  sets := {Y | ∃ X∈u,∃ e s r,∀ i,Pick N q a X e s r (t i) → i∈Y}
  univ_sets := ⟨Set.univ,Filter.univ_mem,0,∅,∅,fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro A B ⟨X,hx,e,s,r,h⟩ p
    exact ⟨X,hx,e,s,r,fun i b => p (h i b)⟩
  inter_sets := by
    rintro A B ⟨X,hx,e,s,r,h⟩ ⟨Y,hy,d,f,g,k⟩
    refine ⟨X ∩ Y,inter_mem hx hy,max e d,s ∪ f,r ∪ g,fun i b => ⟨?_,?_⟩⟩
    · exact h i (b.smaller (le_max_left ..) subset_union_left subset_union_left
        b.1.1 b.2.1.1 b.2.2.1.1)
    exact k i (b.smaller (le_max_right ..) subset_union_right subset_union_right
      b.1.2 b.2.1.2 b.2.2.1.2)

theorem Wide.blocks (h : Wide u N q a) :
    ∃ (v : Ultrafilter ℕ) (t : ℕ → Three),∀ X∈u,∀ e s r,∀ᶠ i in v,Pick N q a X e s r (t i) := by
  obtain ⟨t,ht⟩ := exists_surjective_nat Three
  have : (choose u N q a t).NeBot := by
    rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    rintro ⟨X,hx,e,s,r,f⟩
    obtain ⟨z,p⟩ := h.pick hx e s r
    obtain ⟨i,rfl⟩ := ht z
    exact f i p
  exact ⟨Ultrafilter.of (choose u N q a t),t,fun X hx e s r =>
    Ultrafilter.of_le _ (show {i | Pick N q a X e s r (t i)}∈choose u N q a t from
      ⟨X,hx,e,s,r,fun _ b => b⟩)⟩

structure Projection (u : Ultrafilter ℕ) (N q a : ℕ → ℕ) where
  v : Ultrafilter ℕ
  x : ℕ → ℕ
  y : ℕ → ℕ
  z : ℕ → ℕ
  p : Tendsto x v u
  b : Tendsto y v u
  c : Tendsto z v u
  near : ∀ e : ℕ,∀ᶠ i in v,N (x i)=N (y i) ∧ N (x i)=N (z i) ∧
    q (x i)< q (y i) ∧ q (y i)< q (z i) ∧ (q (z i)-q (x i))^e≤N (x i)
  second : Avoid v x (q ∘ y) (a ∘ y)
  third : Avoid v (fun i => (x i,y i)) (q ∘ z) (a ∘ z)

theorem Wide.project (h : Wide u N q a) : Nonempty (Projection u N q a) := by
  obtain ⟨v,t,k⟩ := h.blocks
  refine ⟨v,(fun i => (t i).1),(fun i => (t i).2.1),(fun i => (t i).2.2),?_,?_,?_,?_,?_,?_⟩
  · intro X hx
    exact (k X (Ultrafilter.mem_coe.mp hx) 1 ∅ ∅).mono fun _ g => g.1
  · intro X hx
    exact (k X (Ultrafilter.mem_coe.mp hx) 1 ∅ ∅).mono fun _ g => g.2.1
  · intro X hx
    exact (k X (Ultrafilter.mem_coe.mp hx) 1 ∅ ∅).mono fun _ g => g.2.2.1
  · intro e
    filter_upwards [k Set.univ univ_mem e ∅ ∅] with i g
    obtain ⟨_,_,_,o,p,x,y,w,_⟩ := g
    exact ⟨o,p,x,y,w⟩
  · intro n w
    filter_upwards [k Set.univ univ_mem 1 {⟨n,w⟩} ∅] with i g
    exact g.2.2.2.2.2.2.2.2.1 ⟨n,w⟩ (mem_singleton_self _)
  intro n w
  filter_upwards [k Set.univ univ_mem 1 ∅ {⟨n,w⟩}] with i g
  exact g.2.2.2.2.2.2.2.2.2 ⟨n,w⟩ (mem_singleton_self _)

#print axioms Pick.smaller
#print axioms Wide.blocks
#print axioms Wide.project
end
end SigmaStrip
