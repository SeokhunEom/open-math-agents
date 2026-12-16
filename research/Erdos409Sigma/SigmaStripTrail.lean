import SigmaStripDirection

/-! An arbitrary number of samples in one narrow strip, independent in order over all preceding samples. -/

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
variable {k : ℕ}
abbrev Picks := ℕ × List ℕ
abbrev Tests := Finset (Probe Picks)
variable {s r : Tests} {x : ℕ} {y : List ℕ}

def Along (N q a : ℕ → ℕ) (X : Set ℕ) (e : ℕ) (s : Tests)
    (x : ℕ) : ℕ → List ℕ → Prop
  | 0, _ => x ∈ X
  | k+1, y => Along N q a X e s x k y.tail ∧ y.headD 0∈X ∧ N x=N (y.headD 0) ∧
      q x< q (y.headD 0) ∧ (q (y.headD 0)-q x)^e≤ N x ∧
      Pass s (x,y.tail) (q (y.headD 0)) (a (y.headD 0))

lemma Along.mono (h : Along N q a X e s x k y) (l : X ⊆ Y) (b : d≤e)
    (c : r ⊆ s) : Along N q a Y d r x k y := by
  induction k generalizing y with
  | zero => exact l h
  | succ k ih =>
    rw [Along] at h ⊢
    exact ⟨ih h.1,l h.2.1,h.2.2.1,h.2.2.2.1,
      (Nat.pow_le_pow_right (Nat.sub_pos_of_lt h.2.2.2.1) b).trans h.2.2.2.2.1,
      fun t ht => h.2.2.2.2.2 t (c ht)⟩

lemma Along.start (h : Along N q a X e s x k y) : x∈X := by
  induction k generalizing y with
  | zero => exact h
  | succ k ih =>
    rw [Along] at h
    exact ih h.1

theorem Wide.list (h : Wide u N q a) (p : X∈u) (e : ℕ) (s : Tests) (k : ℕ) :
    ∃ x y,Along N q a X e s x k y := by
  obtain ⟨n,m,w,b,c⟩ := h X p e (complexity s)
  have g : ∃ i,InStrip N q X n m w i := by
    obtain ⟨i,v,_⟩ := c ∅ (by simp [complexity]) ∅ (by simp)
    exact ⟨i,v⟩
  obtain ⟨x,hx,kx⟩ := cheapest (f:=q) g
  refine ⟨x,?_⟩
  induction k with
  | zero => exact ⟨[],hx.1⟩
  | succ k ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨i,v,z,f⟩ := c _ (cost_special s (x,y)) {q x} (by simp)
    have lt := (kx i v).lt_of_ne (Ne.symm (by simpa using z))
    have sub : q i - q x ≤ w := by
      have := hx.2.2.1
      have := v.2.2.2
      omega
    refine ⟨i::y,?_⟩
    rw [Along]
    exact ⟨hy,v.1,hx.2.1.trans v.2.1.symm,lt,
      (Nat.pow_le_pow_left sub e).trans (b.trans_eq hx.2.1.symm),pass_special f⟩

def series (u : Ultrafilter ℕ) (N q a : ℕ → ℕ) (k : ℕ) (t : ℕ → Picks) : Filter ℕ where
  sets := {Y | ∃ X∈u,∃ e s,∀ i,Along N q a X e s (t i).1 k (t i).2 → i∈Y}
  univ_sets := ⟨Set.univ,Filter.univ_mem,0,∅,fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro A B ⟨X,hx,e,s,h⟩ p
    exact ⟨X,hx,e,s,fun i b => p (h i b)⟩
  inter_sets := by
    rintro A B ⟨X,hx,e,s,h⟩ ⟨Y,hy,d,r,g⟩
    exact ⟨X ∩ Y,inter_mem hx hy,max e d,s ∪ r,fun i b =>
      ⟨h i (b.mono Set.inter_subset_left (le_max_left ..) subset_union_left),
       g i (b.mono Set.inter_subset_right (le_max_right ..) subset_union_right)⟩⟩

def Trail (u v : Ultrafilter ℕ) (N q a : ℕ → ℕ) (x : ℕ → ℕ)
    (k : ℕ) (y : ℕ → List ℕ) :=
  ∀ X∈u,∀ e s,∀ᶠ i in v,Along N q a X e s (x i) k (y i)

theorem Wide.trail (h : Wide u N q a) (k : ℕ) :
    ∃ (v : Ultrafilter ℕ) (x : ℕ → ℕ) (y : ℕ → List ℕ),Trail u v N q a x k y := by
  obtain ⟨t,ht⟩ := exists_surjective_nat Picks
  have : (series u N q a k t).NeBot := by
    rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    rintro ⟨X,hx,e,s,f⟩
    obtain ⟨x,y,z⟩ := h.list hx e s k
    obtain ⟨i,w⟩ := ht (x,y)
    exact f i (by rw [w];exact z)
  exact ⟨Ultrafilter.of (series u N q a k t),fun i => (t i).1,fun i => (t i).2,fun X hx e s =>
    Ultrafilter.of_le _ (show {i | Along N q a X e s (t i).1 k (t i).2}∈series u N q a k t from
      ⟨X,hx,e,s,fun _ b => b⟩)⟩

#print axioms Along.mono
#print axioms Along.start
#print axioms Wide.list
#print axioms Wide.trail
end
end SigmaStrip
