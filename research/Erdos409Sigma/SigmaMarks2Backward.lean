import SigmaMarks2Minima

/-! Pair independence propagates backwards at the quartic boundary. -/

namespace SigmaTrack3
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
open SigmaTables (exps expansion witness)
open SigmaCoding3 (Quad)
open SigmaWidePath (Tables suffix indexed select)
open SigmaConvert3 (Idx State transform)
open SigmaGenericPair (pair)
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
open SigmaTripleStep (space chart Free Independent Cap Limited)
open SigmaJac3 (triple)
open SigmaTables (coords)
open SigmaThreeMin (Step)
variable {v w : ℤ}
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaTables (ringAt)
variable {t : Track u N} {W : Submodule (constants l) (U u)}
variable {x y s Y : U u} {i : ℤ}
open SigmaRigidPaths (Seen Matches OnAny charts)
open SigmaTurning (Frame total)
open Polynomial
variable {L : ℕ → Finset (ℕ → Frame)} {Z : ℕ → ℕ → Frame}
variable {X Y' : ℕ → ℕ} {J₀ : Type} {c : ℕ → J₀}

theorem Track.pure.back (b : t.pure l w) (e : v≤w) : t.pure l v := by
  by_contra h
  have z (i : ℤ) (m : i≤v) : Small u N plain (t.lowest i) := by
    have d : ¬t.pure l i := fun a => h (Track.no_return l m e a b)
    have y : Small u N plain (t.Q i) := by
      by_contra a
      exact Track.stick l d a (m.trans e) b
    exact y.congr ((t.minimum i l d).mono fun _ p => p.symm)
  exact t.no_three (v-2) l (z _ (by omega)) (z _ (by omega)) (z _ (by omega))

theorem Track.drop (l : Tendsto N u atTop) (d : ¬t.pure l v) (e : v≤w) :
    ¬t.pure l w := fun b => d (b.back e)

lemma Track.state (t : Track u N) (l : Tendsto N u atTop) (v : ℤ) :
    Transcendental (constants l) (variableAt u (t.A v)*variableAt u (t.Q v)^2) := by
  rw [←SigmaStateRules.state_eq]
  intro f
  have g := (SigmaTables.mem_constants.mp (SigmaTables.algebraic f)).2
  have i := read_mk.mp g
  obtain ⟨V,b,m⟩ := i (1+1)
  have s : ∀ᶠ n in atTop,((V n ()).image Rat.num).card^(1+1) ≤ n^1 := by
    filter_upwards [b] with n r
    exact (Nat.pow_le_pow_left card_image_le _).trans (by simpa only [pow_one] using r ())
  have d := t.broad v 1 (fun n => ((V n ()).image Rat.num).image Int.natAbs)
    (s.mono fun _ h => (Nat.pow_le_pow_left card_image_le _).trans h)
  obtain ⟨i,e,k⟩ := (d.and m).exists
  apply e
  simpa only [Rat.num_natCast,Int.natAbs_natCast] using
    mem_image_of_mem Int.natAbs (mem_image_of_mem Rat.num k)

#print axioms Track.pure.back
#print axioms Track.drop
#print axioms Track.state
end
end SigmaTrack3
