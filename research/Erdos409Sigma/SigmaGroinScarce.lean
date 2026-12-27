import SigmaGroinBranch
import SigmaCairnExcluded

/-! Dimension counting with arbitrarily many free adjunctions allowed
before the safe field is forced to miss one of the projected outputs. -/

namespace SigmaGroin
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaHarbour (Sample Bundle)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaSail (All)
open SigmaQuint (Offset)
open SigmaTri (Choice first index cl)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad plain)
open SigmaDahlia (Capture transport)
open SigmaMooring (Safe Free Two Recovered Part)
open SigmaReef (Single Triples Full)
open SigmaWake (N_pow)
open SigmaQuota (line enters)
open SigmaFerry (Fresh)
open IntermediateField hiding normal
variable {u v : Ultrafilter ℕ} {V H K p x m M a q r s y b X Y : ℕ → ℕ}
variable {l : Tendsto M u atTop} {ε : ℝ} {d k : ℕ}
variable {E F : IntermediateField ℚ (U u)}

open SigmaZinnia (dimension)
variable {f : ℕ → Offset u M} {D : ℕ → Set (U u)} {R : ℕ → ℕ → ℕ}
variable {t : ℕ → SigmaTri.Sample} {w : ℕ}

def Covers (b : Bundle l x p f R D v t) (E : IntermediateField ℚ (U v)) :=
  ∀ (q : Choice t) (i : ℕ),pull (b.samples.projects q) (N u (current x p (f i).val))∈E →
    pull (b.samples.projects q) (N u (R i))∈E

lemma inside {J : IntermediateField ℚ (U v)} (b : Bundle l x p f R D v t) (q : Choice t)
    (c : Covers b J.acl) (d : ∀ z∈D k,pull b.samples.head z∈J.acl)
    (w : pull (b.samples.projects q) (N u (origin x p))∈J.acl) :
    ∀ i< k,pull (b.samples.projects q) (N u (R i))∈J.acl := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro u₀
    apply c q i
    apply transport _ (b.prior i) (acl_acl _)
    rintro _ (z|rfl|⟨j,h,rfl⟩)
    · rw [b.samples.same b.inputs.mono q z]
      exact d _ (b.inputs.mono u₀.le z)
    · exact w
    exact ih j h (lt_trans h u₀)

lemma labels (b : Bundle l x p f R D v t) (k : ℕ) :
    ∀ z∈pull b.samples.head '' D k,z∈small (rate_top (l.comp b.samples.head)) := by
  rintro _ ⟨a,e,rfl⟩
  exact SigmaDouble.along_map (l:=l) b.samples.head (SigmaTables.mem_constants.mp (b.inputs.shared k e)).1

theorem scarce_of (b : Bundle l x p f R D v t)
    (cap : ∀ᶠ i in u,0< origin x p i ∧ origin x p i≤ M i^w) (a : 0<ε) (depth : ℕ) :
    ∃ J : IntermediateField ℚ (U v),Safe (l.comp b.samples.head) ε depth J ∧ ¬Covers b J.acl := by
  obtain ⟨k,g⟩ := SigmaMooring.linear (l.comp b.samples.head) a depth w
  obtain ⟨m,h⟩ := g _ ((b.inputs.finite k).image (pull b.samples.head)) (labels b k)
  obtain ⟨q,e⟩ := b.samples.free k m
  have r (q : Choice t) : ∀ᶠ i in v,0< (origin x p ∘ index t q) i ∧
      (origin x p ∘ index t q) i≤ (M ∘ first t) i^w := by
    filter_upwards [(b.samples.projects q).eventually cap] with i p
    simpa only [Function.comp_apply,b.samples.scale q] using p
  obtain ⟨T,t,c,d,a⟩ := h (fun j => origin x p ∘ index _ (q j)) (fun j => r (q j))
  refine ⟨_,c,?_⟩
  intro z
  have j := dimension (F:=T) e (fun w =>
    inside b (q w.1) z (k:=k) (fun z l => d ⟨z,l,rfl⟩)
      (by rw [show pull (b.samples.projects (q w.1)) (N u (origin x p))=_
        from pull_at (b.samples.projects (q w.1)) (origin x p)];exact a w.1)
      w.2.val w.2.isLt)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at j
  exact t.not_ge j

theorem scarce (s : Sample u x M H K p) (b : Bundle s.top x p f R D v t)
    (a : 0<ε) (depth : ℕ) :
    ∃ J : IntermediateField ℚ (U v),
      Safe (s.top.comp b.samples.head) ε depth J ∧ ¬Covers b J.acl :=
  scarce_of b (SigmaHarbour.start s) a depth


theorem missing (s : Sample u x M H K p) (b : Bundle s.top x p f R D v t)
    (a : 0<ε) (depth : ℕ) :
    ∃ (o : Choice t) (i : ℕ) (J : IntermediateField ℚ (U v)),
      Safe (s.top.comp b.samples.head) ε depth J ∧
      Lost v J (current x p (f i).val ∘ index t o) (after x p (f i).val ∘ index t o) := by
  obtain ⟨J,e,w⟩ := scarce s b a depth
  unfold Covers at w
  push Not at w
  obtain ⟨o,i,k,z⟩ := w
  exact ⟨o,i,J,e,SigmaFrith.lost (b.samples.projects o) k (b.seq.shows i) z⟩

#print axioms Covers
#print axioms inside
#print axioms labels
#print axioms scarce_of
#print axioms scarce
#print axioms missing

end
end SigmaGroin

