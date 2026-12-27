import SigmaGroinProjected

/-! On one projected scale a fixed type of exception survives all
positive tolerances and all finite bounds on adjunction depth. -/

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

open SigmaHarbour (Returns)
open SigmaVojta.Orbit (Chain)
variable {π P W : ℕ → ℕ} {L : Tendsto W v atTop}

inductive Kind
  | ordinary
  | mixed
  | four

def State (u : Ultrafilter ℕ) (E : IntermediateField ℚ (U u))
    (M X Y a q r s y b : ℕ → ℕ) (c : Kind) :=
  match c with
  | .ordinary =>
    (∀ᶠ i in u,Triple (M i) (X i) (Y i) (a i) (q i) (r i) (y i) (b i)) ∧ Fresh E a q r
  | .mixed =>
    (∀ᶠ i in u,Hybrid (M i) (X i) (Y i) (a i) (q i) (r i) (y i) (b i)) ∧ MixedFresh E a q r Y
  | .four =>
    (∀ᶠ i in u,Tetra (M i) (X i) (Y i) (a i) (q i) (r i) (s i) (y i) (b i)) ∧
      FourFresh E a q r s y b

def Recurs (u : Ultrafilter ℕ) (x M p : ℕ → ℕ) (d : ℕ)
    (L : Tendsto W v atTop) (c : Kind) :=
  ∀ ε : ℝ,0<ε → ∀ D : ℕ,∃ (π m : ℕ → ℕ) (E : IntermediateField ℚ (U v))
    (a q r s y b : ℕ → ℕ),Site u v x M p W π m d ∧ Safe L ε D E ∧
    Lost v E (origin x (location p π m)) (next x (location p π m)) ∧
    State v E W (origin x (location p π m)) (next x (location p π m)) a q r s y b c

theorem recurring (s : Sample u x M H K p) (cap : ∀ i,x (K i+M i+H i)^d ≤ M i^(7*d+1)) :
    ∃ (v : Ultrafilter ℕ) (W : ℕ → ℕ) (L : Tendsto W v atTop),
      Recurs u x M p d L .ordinary ∨ Recurs u x M p d L .mixed ∨ Recurs u x M p d L .four := by
  obtain ⟨v,W,L,h⟩ := uniform s cap
  refine ⟨v,W,L,?_⟩
  by_contra! z
  obtain ⟨z₁,z₂,z₃⟩ := z
  unfold Recurs at z₁ z₂ z₃
  push Not at z₁ z₂ z₃
  obtain ⟨u₁,p₁,d₁,k₁⟩ := z₁
  obtain ⟨u₂,p₂,d₂,k₂⟩ := z₂
  obtain ⟨u₃,p₃,d₃,k₃⟩ := z₃
  let ε := min (min u₁ u₂) (min u₃ 1)
  have a₀ : 0<ε := lt_min (lt_min p₁ p₂) (lt_min p₃ one_pos)
  have a₁ : ε≤ u₁ := (min_le_left _ _).trans (min_le_left _ _)
  have a₂ : ε≤ u₂ := (min_le_left _ _).trans (min_le_right _ _)
  have a₃ : ε≤ u₃ := (min_le_right _ _).trans (min_le_left _ _)
  have e : ε≤1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨π,m,E,a,q,r,s,y,b,t⟩ := h ε a₀ e (d₁+d₂+d₃+3) (by omega)
  have f (u : ℝ) (d : ℕ) (c : ε≤ u) (k : d≤ d₁+d₂+d₃+3) : Safe L u d E :=
    fun _ _ _ g w => (t.safe g (w.trans k)).trans_le c
  rcases t.branch with j|j|j
  · exact k₁ π m E a q r s y b t.site (f _ _ a₁ (by omega)) t.lost j
  · exact k₂ π m E a q r s y b t.site (f _ _ a₂ (by omega)) t.lost j
  exact k₃ π m E a q r s y b t.site (f _ _ a₃ (by omega)) t.lost j

def Obstruction (x : ℕ → ℕ) (d : ℕ) :=
  ∃ (u : Ultrafilter ℕ) (M H K p : ℕ → ℕ) (v : Ultrafilter ℕ)
    (W : ℕ → ℕ) (L : Tendsto W v atTop),Sample u x M H K p ∧
    (∀ i,x (K i+M i+H i)^d ≤ M i^(7*d+1)) ∧
    (Recurs u x M p d L .ordinary ∨ Recurs u x M p d L .mixed ∨ Recurs u x M p d L .four)

theorem necessary (s : Chain x) (r : Returns x) (d : ℕ) (p : 0< d) : Obstruction x d := by
  obtain ⟨u,M,H,K,P,t,c⟩ := SigmaHarbour.sample s p r
  obtain ⟨v,W,L,b⟩ := recurring t c
  exact ⟨u,M,H,K,P,v,W,L,t,c,b⟩

theorem above (s : Chain x) (k : 0< d) (h : ¬Obstruction x d) :
    ∃ d : ℕ,0< d ∧ ∃ T : ℕ,∀ j≥ T,j^(7*d+1)< x j^d := by
  by_contra! r
  exact h (necessary s r d k)

#print axioms Kind
#print axioms State
#print axioms Recurs
#print axioms recurring
#print axioms Obstruction
#print axioms necessary
#print axioms above

end
end SigmaGroin

