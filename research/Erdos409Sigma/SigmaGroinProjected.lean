import SigmaGroinNeighbors

/-! Preserve arbitrary subpower left and right neighborhoods and the
chosen endpoint bound in every projected transition. -/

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

open SigmaCoast (Cross)
open SigmaHeavy (Rough)
variable {π P W : ℕ → ℕ}

abbrev location (p π m : ℕ → ℕ) := fun i => p (π i)+m i
abbrev next (x P : ℕ → ℕ) := fun i => x (P i+1)

def Region (x : ℕ → ℕ) (M P n d : ℕ) :=
  n≤ P ∧ ∀ j,P≤ j+n → j≤ P+n → Rough M (x j) ∧ x j≤ M^9 ∧ x j^d ≤ M^(7*d+1)

def Nearby (v : Ultrafilter ℕ) (x W P : ℕ → ℕ) (d : ℕ) :=
  ∀ n : ℕ → ℕ,Dash v W n → ∀ᶠ i in v,Region x (W i) (P i) (n i) d

theorem nearby (s : Sample u x M H K p) (cap : ∀ i,x (K i+M i+H i)^d ≤ M i^(7*d+1))
    (c : Cross u v M W π m) : Nearby v x W (location p π m) d := by
  obtain ⟨k,w⟩ := radius s
  have l : Tendsto W v atTop := c.equal ▸ s.top.comp c.top
  intro n t
  filter_upwards [c.top.eventually w,c.tiny.add t l (k+1)] with i h g
  have z : M (π i)=W i := congrFun c.equal i
  rw [Pi.add_apply,←z] at g
  obtain ⟨r,y,e⟩ := (h _ g).shift
  rw [←z]
  unfold Region location
  refine ⟨by omega,?_⟩
  intro j a b
  obtain ⟨u,w⟩ := e j a b
  exact ⟨u,w,(Nat.pow_le_pow_left (s.chain.inc.monotone (b.trans y)) _).trans (cap _)⟩

lemma Nearby.cap (w : Nearby u x M P d) (l : Tendsto M u atTop) :
    ∀ᶠ i in u,x (P i)^d ≤ M i^(7*d+1) :=
  (w _ (SigmaRange.const l 0)).mono fun _ h => (h.2 _ le_rfl le_rfl).2.2

lemma Nearby.rows (w : Nearby u x M P d) (l : Tendsto M u atTop) (h : SigmaVojta.Orbit.Chain x)
    (t : Dash u M m) : ∀ᶠ i in u,m i≤ P i ∧ ∀ j,P i≤ j+m i → j≤ P i+m i →
      Shape (M i) (x j) ∧ Possible (M i) (x j) (x (j+1)) := by
  have g := (t.succ l).succ l
  filter_upwards [w _ g,l.eventually (eventually_ge_atTop 256)] with i e q
  simp only [Pi.add_apply,Pi.one_apply,Region] at e
  obtain ⟨r,b⟩ := e
  refine ⟨by omega,?_⟩
  intro j a c
  have u := b j (by omega) (by omega)
  have v := b (j+1) (by omega) (by omega)
  have y := b (j+1+1) (by omega) (by omega)
  have s : Shape (M i) (x j) := ⟨u.1,SigmaOutcrop.classify h (by omega) u.1 v.1 u.2.1⟩
  have s' : Shape (M i) (x (j+1)) := ⟨v.1,SigmaOutcrop.classify h (by omega) v.1 y.1 v.2.1⟩
  exact ⟨s,adjacent h q u.2.1 v.2.1 s s'⟩

structure Site (u v : Ultrafilter ℕ) (x M p W π m : ℕ → ℕ) (d : ℕ) : Prop where
  cross : Cross u v M W π m
  spread : Broad v W (origin x (location p π m))
  around : Nearby v x W (location p π m) d

lemma site (s : Sample u x M H K p) (cap : ∀ i,x (K i+M i+H i)^d ≤ M i^(7*d+1))
    (t : Dash u M m) (g : Tendsto π v u) (eq : M ∘ π=W) :
    Site u v x M p W π (m ∘ π) d := by
  subst W
  have c : Cross u v M (M ∘ π) π (m ∘ π) := ⟨g,rfl,fun k => g.eventually (t k)⟩
  exact ⟨c,fun k D h => g.eventually (wide s t k D h),nearby s cap c⟩

structure Point (u : Ultrafilter ℕ) (x M p : ℕ → ℕ) (d : ℕ)
    (L : Tendsto W v atTop) (ε : ℝ) (D : ℕ) (π m : ℕ → ℕ)
    (E : IntermediateField ℚ (U v)) (a q r s y b : ℕ → ℕ) : Prop where
  site : Site u v x M p W π m d
  safe : Safe L ε D E
  lost : Lost v E (origin x (location p π m)) (next x (location p π m))
  branch : Branch v E W (origin x (location p π m)) (next x (location p π m)) a q r s y b

theorem uniform (s : Sample u x M H K p) (cap : ∀ i,x (K i+M i+H i)^d ≤ M i^(7*d+1)) :
    ∃ (v : Ultrafilter ℕ) (W : ℕ → ℕ) (L : Tendsto W v atTop),
      ∀ ε : ℝ,0<ε → ε≤1 → ∀ D : ℕ,3≤ D →
        ∃ (π m : ℕ → ℕ) (E : IntermediateField ℚ (U v)) (a q r s y b : ℕ → ℕ),
          Point u x M p d L ε D π m E a q r s y b := by
  obtain ⟨f,R,B,v,t,w⟩ := SigmaHarbour.bundle_of s (SigmaCairn.excluded s)
  refine ⟨v,_,s.top.comp w.samples.head,?_⟩
  intro ε a b D n
  obtain ⟨o,i,J,j,z⟩ := missing s w a D
  have g := w.samples.projects o
  have e : M ∘ index t o=M ∘ first t := funext (w.samples.scale o)
  have q := site s cap (m:=(f i).val) (f i).property g e
  have p₀ := g.eventually (possible s (m:=(f i).val) (f i).property)
  have p₁ : ∀ᶠ k in v,Possible ((M ∘ first t) k) ((current x p (f i).val ∘ index t o) k)
      ((after x p (f i).val ∘ index t o) k) := by
    rw [←e]
    exact p₀
  obtain ⟨a,q₀,r,s₀,y,b₀,r₀⟩ := expose (j.reduce n) b p₁ z
  exact ⟨_,_,J,a,q₀,r,s₀,y,b₀,q,j,z,r₀⟩

#print axioms location
#print axioms next
#print axioms Region
#print axioms Nearby
#print axioms nearby
#print axioms Nearby.cap
#print axioms Nearby.rows
#print axioms Site
#print axioms site
#print axioms Point
#print axioms uniform

end
end SigmaGroin

