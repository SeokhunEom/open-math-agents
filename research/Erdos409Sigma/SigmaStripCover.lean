import SigmaStripFrames

/-! A set with bounded vertical fibres and a bounded family of curves on every short interval. The same conclusion holds for a finite union. -/

namespace SigmaStripCover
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
open SigmaStrip (Probe complexity Pass)
open SigmaStripSample (Spread)
open SigmaGenericPair (Diffuse)
open SigmaSieve (Chain)
abbrev Pair := ℕ × ℕ
variable {n m d b e k w : ℕ} {E F : Finset Pair} {V W : Set Pair}
variable {X Y : Set ℕ} {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}

def Fibres (d : ℕ) (V : Set Pair) :=
  ∀ q : ℕ,∀ S : Finset ℕ,(∀ a∈S,(q,a)∈V) → S.card ≤ d

def Local (n d : ℕ) (V : Set Pair) :=
  ∀ m w : ℕ,w^d ≤ n → ∃ s : Finset (Probe Unit),complexity s≤ d ∧
    ∃ z : Finset ℕ,z.card≤ d ∧ ∀ q a,(q,a)∈V → m≤ q → q≤ m+w → q∈z ∨ ¬Pass s () q a

structure Narrow (n d : ℕ) (V : Set Pair) : Prop where
  vertical : Fibres d V
  strips : Local n d V

lemma power (p : 0 < n) (h : b ≤ d) (g : w^d ≤ n) : w^b ≤ n := by
  by_cases z : w=0
  · rw [z]
    exact (Nat.pow_le_pow_left (Nat.zero_le 1) b).trans (by simpa)
  exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero z) h).trans g

lemma empty (n d : ℕ) : Narrow n d ∅ := by
  constructor
  · intro q S h
    have z : S=∅ := eq_empty_iff_forall_notMem.mpr fun i hi => h i hi
    simp [z]
  intro m w _
  exact ⟨∅,by simp [complexity],∅,by simp,fun _ _ h => False.elim h⟩

lemma Narrow.larger (h : Narrow n d V) (p : 0 < n) (l : d ≤ e) : Narrow n e V := by
  refine ⟨fun q S t => (h.vertical q S t).trans l,?_⟩
  intro m w g
  obtain ⟨s,b,z,c,a⟩ := h.strips m w (power p l g)
  exact ⟨s,b.trans l,z,c.trans l,a⟩

theorem Narrow.join (h : Narrow n d V) (g : Narrow n e W) (p : 0 < n) :
    Narrow n (d+e) (V ∪ W) := by
  constructor
  · intro q S k
    let f := fun i => (q,i)∈V
    have a := h.vertical q (S.filter f) (fun _ m => (mem_filter.mp m).2)
    have b := g.vertical q (S.filter fun i => ¬f i) (fun i m =>
      (k i (mem_filter.mp m).1).resolve_left (mem_filter.mp m).2)
    rw [←card_filter_add_card_filter_not f (s:=S)]
    exact Nat.add_le_add a b
  intro m w y
  obtain ⟨s,c,z,u,i⟩ := h.strips m w (power p (Nat.le_add_right ..) y)
  obtain ⟨t,f,r,b,j⟩ := g.strips m w (power p (Nat.le_add_left ..) y)
  have bound : complexity (s ∪ t) ≤ d+e := by
    apply le_trans _ (Nat.add_le_add c f)
    unfold complexity
    rw [←sum_union_inter]
    exact Nat.le_add_right ..
  refine ⟨s ∪ t,bound,z ∪ r,(card_union_le ..).trans (Nat.add_le_add u b),?_⟩
  rintro q a (x|x) l o
  · exact (i q a x l o).imp (mem_union_left _)
      (fun n w => n (fun v m => w v (mem_union_left _ m)))
  exact (j q a x l o).imp (mem_union_right _)
    (fun n w => n (fun v m => w v (mem_union_right _ m)))

#print axioms power
#print axioms empty
#print axioms Narrow.larger
#print axioms Narrow.join
end
end SigmaStripCover
