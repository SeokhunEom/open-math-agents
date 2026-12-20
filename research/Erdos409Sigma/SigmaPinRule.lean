import SigmaPinScreen
import SigmaForecastCommon

/-! A deterministic successor rule using the machine tests, the cubic law and the root direction. -/

namespace SigmaPin
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaGenericPair (variableAt)
open SigmaTables (constants plain)
open SigmaLookup (Short lookup on_label)
open SigmaWidePath (Tables)
open SigmaTiny (Thin)
variable {u : Ultrafilter ℕ} {N K L : ℕ → ℕ} {l : Tendsto N u atTop}
variable {T : Set (U u)} {x y z : U u} {a q : ℕ → ℕ} {k : ℕ}
open SigmaPackBox (Low Fit width)
open SigmaTri (field)
open SigmaQuint (Window origin node here Offset)
variable {d : ℕ} {A Q : ℕ → ℕ → ℕ} {j : Offset u N}
open SigmaTri (val source)
open SigmaQuint (pick next Captures zero)
variable {I : Type} {Z : I → U u}
open SigmaShortRank (Robust Spans promote)
open SigmaBox (Preserves locus Natural)

open SigmaCorrespondence (Step phi)
variable {j' : Offset u N}
open SigmaLookup (Small)
open SigmaProbes (sample lift form tables determined)
variable [Fintype I] {o y₁ y₂ : ℕ → I → ℚ} {r : ℕ → ℚ}
open SigmaProbes (Fresh)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaProbes (equation)
open SigmaForecast (Source Tested point readAt InBox transition)
variable {b m : ℕ} {C : ℕ → Machine I b} {e f g : ℕ → Duo I}

def Allows (L : ℕ) (c : Machine I b) (e f : Duo I) :=
  c.ok f.1 ∧ c.ok f.2 ∧ Screen L c.one f.2 ∧ c.laws (equation c.one e.1 e.2 f.1 f.2)

def rule (L : ℕ) (c : Machine I b) (e : Duo I) :=
  if h : ∃ f,Allows L c e f then h.choose else 0

lemma chosen {L : ℕ} {c : Machine I b} {e f : Duo I} (h : Allows L c e f) :
    Allows L c e (rule L c e) := by
  have t : ∃ f,Allows L c e f := ⟨f,h⟩
  rw [rule,dite_eq_left t]
  exact t.choose_spec

abbrev select (L : ℕ → ℕ) (C : ℕ → Machine I b) (i : ℕ) := rule (L i) (C i)

lemma listed (s : Setup l (box N) m Z C) (t : Small u N plain L) :
    Small u N plain (select L C) :=
  (t.pair s.listed).map fun p => rule p.1 p.2

lemma eligible (v : Source l (box N) m Z) (s : Setup l (box N) m Z C)
    (a : Small u N plain y₁)
    (q : ∀ᶠ i in u,width m N i^2≤ L i)
    (h : ∀ᶠ i in u,Screen (L i) (C i).one (y₁ i)) :
    Eligible l (width m N) (form (lift u y₁) Z) := by
  unfold Screen at h
  rcases Ultrafilter.eventually_or.mp h with z|z
  · exact .inl (v.out s a z)
  right
  filter_upwards [large s.one z,q] with i p y
  exact lt_of_le_of_lt (by exact_mod_cast y) p

#print axioms chosen
#print axioms listed
#print axioms eligible
end
end SigmaPin
