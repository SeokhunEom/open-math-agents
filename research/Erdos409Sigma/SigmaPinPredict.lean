import SigmaPinActual

/-! Predict the successor up to a narrow rational ratio with one rule at every subpower position. -/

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
open SigmaRange (Dash)
variable {a₀ : ℕ → ℕ}

theorem Frame.predict (z : Frame l A Q T k Z) (w : Window u N d A Q)
    (m₀ : 4≤ m) (c : Isolated l (width m N) (field l T : Set (U u)))
    (s : Setup l (box N) m Z C) (t : Dash u N a₀) (a : Small u N plain e)
    (h : ∀ᶠ i in u,readAt (e i) (sample Z i) (A i (a₀ i)) (Q i (a₀ i))) :
    ∃ f : ℕ → Duo I,Small u N plain f ∧ ∀ᶠ i in u,
      readAt (f i) (sample Z i) (A i (a₀ i+1)) (Q i (a₀ i+1)) ∧
      (C i).laws (equation (C i).one (e i).1 (e i).2 (f i).1 (f i).2) ∧
      Match (width m N i) (select (limit N d) C i (e i)) (f i) := by
  let j : Offset u N := ⟨a₀,t⟩
  have h₀ := (SigmaForecast.read e Z A Q a₀).mpr h
  obtain ⟨f,b,r,p⟩ := z.trueNext (j:=j) w (z.source w (show m≠0 by omega)) s a h₀
  let g := fun i => select (limit N d) C i (e i)
  have x : Small u N plain (limit N d) := SigmaLookup.table u N plain fun n _ => SigmaQuint.floor d n
  have y : Small u N plain g := ((listed s x).pair a).map fun e => e.1 e.2
  have rel := z.trial (j:=j) w m₀ c s a h₀ r y (p.mono fun _ v => chosen v)
  refine ⟨f,b,?_⟩
  filter_upwards [(SigmaForecast.read f Z A Q (inc l j).val).mp r,p,
    rel.matching z.free y b] with i g₁ g₂ g₃
  exact ⟨g₁,g₂.2.2.2,g₃⟩

#print axioms Frame.predict
end
end SigmaPin
