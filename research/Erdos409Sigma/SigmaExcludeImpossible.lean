import SigmaExcludeCost

/-! A family with all listed short windows at nearby levels cannot have the return property. -/

namespace SigmaExclude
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaWidePath (Tables suffix)
open SigmaRecurrence (atStep Follows companion block)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure)
open SigmaCorrespondence (Linear)
open SigmaTrack3 (Track)
open SigmaTripleStep (Cap)
open SigmaGenericPair (pair)
variable {d e m n j k : ℕ} {M p b q a r : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
variable {c : Fin (d+1) → constants l}
variable {x y : U u} {t : Track u N}
open SigmaPackBox (Low Fit width controlled)
variable {B K : ℕ → ℕ} {I J : Type} {Z : I → U u}


open SigmaProbes
open SigmaCorrespondence (Step)
open SigmaRewind (Series Middle Center)
open SigmaForecast (point state Duo Vec readAt Law InBox Tested Source Rigid Program)
open SigmaSharp (belongs)
variable {s : Series u N} {G H : ℕ → ℕ}
open SigmaReach (Slow Stage Early roundUp dyadic listed_round bucket)
variable {R P : ℕ → ℕ} {X Y : Type}
open SigmaReach (afterAt observe row startAt nextAt bounds)
open SigmaRemove (Enough)
open SigmaRange (Dash Album Frame)
variable {D : ℕ → ℕ → Duo I} {b₀ : ℕ → I → ℕ} {tags : I → Option Bool}
open SigmaStride (Recurs budget window)
open SigmaRecurrence (period tests horizon)
variable {h : ℕ → ℕ}

theorem impossible (st : Album u N A Q) (r : SigmaRepeat.Returns u N A Q) : False := by
  obtain ⟨I,j,h,d,e,g⟩ := SigmaRepeat.pattern st r
  obtain ⟨m,y,b⟩ := SigmaRange.dominate st.top (cost st.top d)
  obtain ⟨M,c,v⟩ := st.get m y
  have x (a : ℕ) : ∀ᶠ i in u,¬Recurs a (h i) (m i) (A i) (Q i) := by
    have f := (((SigmaRange.const st.top (period (a+1))).mul d).succ st.top).change c.ge
    filter_upwards [fit st.top a,c.le,b a,e,v.run,f 1] with i t l w z q o
    intro h₀
    simp only [pow_one,Pi.add_apply,Pi.one_apply] at o
    exact Nat.not_lt_of_ge w (SigmaStride.ceiling z o h₀ q (Nat.pow_le_pow_left l _) t)
  have u₀ : ∀ᶠ i in u,∀ a ∈ range (Module.finrank ℚ (Vec I)+1),
      ¬Recurs a (h i) (m i) (A i) (Q i) := by
    rw [eventually_all_finset]
    exact fun a _ => x a
  obtain ⟨i,f,t⟩ := (u₀.and (g m y)).exists
  obtain ⟨a,l,p⟩ := SigmaStride.project t
  exact f a l p

#print axioms impossible
end
end SigmaExclude
