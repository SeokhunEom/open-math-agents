import SigmaPinPattern

/-! The common recurrence has short cost, so it contradicts the translated prime cycle bound. -/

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
open SigmaRepeat (Seed Returns Pattern)
open SigmaForecast (Program)
variable {D : ℕ → ℕ → Duo I}

open SigmaStride (Recurs)
open SigmaRecurrence (period)

theorem Frame.impossible (z : Frame l A Q T k Z) (w : Window u N d A Q)
    (s : Returns u N A Q) (p : ∀ b,Dash u N b → Program l b Z A Q D) : False := by
  obtain ⟨h,r,e,g⟩ := z.pattern s p
  obtain ⟨m,y,b⟩ := SigmaRange.dominate l (SigmaExclude.cost l r)
  have t := w.series l
  have x (a : ℕ) : ∀ᶠ i in u,¬Recurs a (h i) (m i) (A i) (Q i) := by
    have low : ∀ᶠ i in u,N i≤ limit N d i^2 := t.low
    have f := (((SigmaRange.const l (period (a+1))).mul r).succ l).change low
    filter_upwards [SigmaExclude.fit l a,t.high,b a,e,run w y,f 1] with i t₁ l₁ w₁ z₁ q o
    intro h₀
    simp only [pow_one,Pi.add_apply,Pi.one_apply] at o
    exact Nat.not_lt_of_ge w₁ (SigmaStride.ceiling z₁ o h₀ q (Nat.pow_le_pow_left l₁ _) t₁)
  have u₀ : ∀ᶠ i in u,∀ a ∈ range (Module.finrank ℚ (Vec I)+1),
      ¬Recurs a (h i) (m i) (A i) (Q i) := by
    rw [eventually_all_finset]
    exact fun a _ => x a
  obtain ⟨i,f,t⟩ := (u₀.and (g m y)).exists
  obtain ⟨a,j,p⟩ := SigmaStride.project t
  exact f a j p

#print axioms Frame.impossible
end
end SigmaPin
