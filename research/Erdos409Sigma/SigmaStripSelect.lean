import SigmaStripFree

/-! Three samples in one narrow interval. The polynomial tests for later samples may be chosen after seeing the earlier samples. -/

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

abbrev Probe (J : Type) := Σ n : ℕ,J → Weights n

def Pass (s : Finset (Probe J)) (j : J) (x y : ℕ) :=
  ∀ t∈s, t.2 j≠0 → atPoint (t.2 j) (x,y)≠0

def complexity (s : Finset (Probe J)) := ∑ t∈s,(t.1+1)

def specializeTo (s : Finset (Probe J)) (j : J) : Finset (Probe Unit) :=
  s.image fun t => ⟨t.1,fun _ => t.2 j⟩

lemma cost_special (s : Finset (Probe J)) (j : J) :
    complexity (specializeTo s j) ≤ complexity s :=
by
  classical
  induction s using Finset.induction_on with
  | empty => simp [specializeTo,complexity]
  | @insert x s hx ih =>
    unfold specializeTo complexity at *
    rw [image_insert,sum_insert hx]
    by_cases e : (⟨x.1,fun _ => x.2 j⟩ : Probe Unit)∈s.image (fun t => (⟨t.1,fun _ => t.2 j⟩ : Probe Unit))
    · rw [insert_eq_of_mem e]
      exact ih.trans (Nat.le_add_left ..)
    rw [sum_insert e]
    exact Nat.add_le_add_left ih _

lemma pass_special {s : Finset (Probe J)} {j : J} {x y : ℕ}
    (h : Pass (specializeTo s j) () x y) : Pass s j x y :=
  fun _ ht => h _ (mem_image_of_mem _ ht)

def InStrip (N q : ℕ → ℕ) (X : Set ℕ) (n m w i : ℕ) :=
  i∈X ∧ N i=n ∧ m≤ q i ∧ q i≤ m+w

def Wide (u : Ultrafilter ℕ) (N q a : ℕ → ℕ) :=
  ∀ X∈u,∀ e d : ℕ,∃ n m w : ℕ, w^e≤ n ∧
    ∀ s : Finset (Probe Unit),complexity s≤ d → ∀ z : Finset ℕ,z.card≤2 →
      ∃ i,InStrip N q X n m w i ∧ q i∉z ∧ Pass s () (q i) (a i)

abbrev Three := ℕ × ℕ × ℕ

def Pick (N q a : ℕ → ℕ) (X : Set ℕ) (e : ℕ) (s : Finset (Probe ℕ))
    (r : Finset (Probe (ℕ × ℕ))) (z : Three) :=
  z.1∈X ∧ z.2.1∈X ∧ z.2.2∈X ∧ N z.1=N z.2.1 ∧ N z.1=N z.2.2 ∧
  q z.1< q z.2.1 ∧ q z.2.1< q z.2.2 ∧ (q z.2.2-q z.1)^e≤ N z.1 ∧
  Pass s z.1 (q z.2.1) (a z.2.1) ∧ Pass r (z.1,z.2.1) (q z.2.2) (a z.2.2)

lemma cheapest {f : ℕ → ℕ} {p : ℕ → Prop} (h : ∃ i,p i) :
    ∃ i,p i ∧ ∀ j,p j → f i≤ f j := by
  have a : ∃ n,∃ i,p i ∧ f i=n := by
    obtain ⟨i,hi⟩ := h
    exact ⟨_,i,hi,rfl⟩
  obtain ⟨i,hi,e⟩ := Nat.find_spec a
  exact ⟨i,hi,fun j hj => e.le.trans (Nat.find_min' a ⟨j,hj,rfl⟩)⟩

theorem Wide.pick (p : Wide u N q a) (hx : X∈u) (e : ℕ) (s : Finset (Probe ℕ))
    (r : Finset (Probe (ℕ × ℕ))) : ∃ z,Pick N q a X e s r z := by
  obtain ⟨n,m,w,b,h⟩ := p X hx e (complexity s+complexity r)
  have t : ∃ i,InStrip N q X n m w i := by
    obtain ⟨i,v,_⟩ := h ∅ (by simp [complexity]) ∅ (by simp)
    exact ⟨i,v⟩
  obtain ⟨i,hi,li⟩ := cheapest (f:=q) t
  let s' := specializeTo s i
  have cs : complexity s' ≤ complexity s := cost_special _ _
  have u : ∃ j,InStrip N q X n m w j ∧ q i< q j ∧ Pass s i (q j) (a j) := by
    obtain ⟨j,v,z,f⟩ := h s' (by omega) {q i} (by simp)
    exact ⟨j,v,(li j v).lt_of_ne (Ne.symm (by simpa using z)),pass_special f⟩
  obtain ⟨j,hi',lj⟩ := cheapest (f:=q) u
  let r' := specializeTo r (i,j)
  have cr : complexity r' ≤ complexity r := cost_special _ _
  have c : complexity (s' ∪ r')≤ complexity s+complexity r :=
  by
    apply le_trans _ (Nat.add_le_add cs cr)
    unfold complexity
    rw [←sum_union_inter]
    exact Nat.le_add_right ..
  obtain ⟨k,v,z,f⟩ := h _ c {q i,q j} ((card_insert_le ..).trans (by simp))
  simp only [mem_insert,mem_singleton,not_or] at z
  have sj : Pass s' () (q k) (a k) := fun _ m => f _ (mem_union_left _ m)
  have rk : Pass r' () (q k) (a k) := fun _ m => f _ (mem_union_right _ m)
  have gt := (lj k ⟨v,(li k v).lt_of_ne (Ne.symm z.1),pass_special sj⟩).lt_of_ne (Ne.symm z.2)
  refine ⟨(i,j,k),hi.1,hi'.1.1,v.1,hi.2.1.trans hi'.1.2.1.symm,hi.2.1.trans v.2.1.symm,
    hi'.2.1,gt,?_,hi'.2.2,pass_special rk⟩
  change (q k-q i)^e≤ N i
  rw [hi.2.1]
  exact (Nat.pow_le_pow_left (show q k-q i≤ w by
    have := hi.2.2.1
    have := v.2.2.2
    omega) e).trans b

#print axioms cost_special
#print axioms pass_special
#print axioms cheapest
#print axioms Wide.pick
end
end SigmaStrip
