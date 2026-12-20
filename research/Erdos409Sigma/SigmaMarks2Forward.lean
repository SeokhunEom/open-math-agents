import SigmaMarks2Marks
import SigmaMarks2Packet

/-! A dependent pair with unlisted minimum forces every later pair to be dependent. -/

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

lemma Track.stick (l : Tendsto N u atTop) (x : ¬t.pure l v) (z : ¬Small u N plain (t.Q v))
    (e : v≤w) : ¬t.pure l w := by
  intro y
  obtain ⟨m,b⟩ := not_short z
  obtain ⟨k,i⟩ := y.label
  let h := k+m+5
  let j := (w-v).toNat
  have d : 5≤h := by dsimp [h];omega
  have f (A : ℤ → ℕ → ℕ) : atIndex (suffix A v) 0=A v := by funext i;simp [atIndex,suffix]
  have g : SigmaCofactor.Marked u N (atIndex (suffix t.Q v) 0) (atIndex (suffix t.A v) 0) (12*h) :=
    by rw [f,f];exact Track.marked l x (12*h)
  rcases packet l d (by omega : 3≤j+3) g (t.pairs v) (t.run v (j+3)) with a|⟨Z,c,p⟩
  · apply b
    apply SigmaShortRank.down (m:=h) _ (by dsimp [h];omega)
    obtain ⟨V,s,r⟩ := a
    refine ⟨V,s,?_⟩
    filter_upwards [t.minimum v l x,r] with i b₀ s
    simpa only [suffix,Nat.cast_zero,add_zero,b₀] using s
  have q (A : ℤ → ℕ → ℕ) : atIndex (suffix A v) j=A w := by
    funext i
    simp only [atIndex,suffix,show v+(j:ℤ)=w by dsimp [j];omega]
  exact eliminate (l:=l) p (SigmaShortRank.down c (by dsimp [h];omega : k≤3*h)) (by omega : j≤j+3)
    (by rw [q,q];exact i)

lemma Track.no_return (l : Tendsto N u atTop) (e : i≤v) (f : v≤w)
    (a : t.pure l i) (b : t.pure l w) : t.pure l v := by
  have h (n : ℕ) (q : i+n≤v) : t.pure l (i+n) := by
    induction n with
    | zero => simpa using a
    | succ n ih =>
      rw [Nat.cast_succ,←add_assoc]
      by_contra g
      exact Track.stick l g (ih (by omega)).fresh (by omega) b
  simpa only [show i+((v-i).toNat:ℤ)=v by omega] using h (v-i).toNat (by omega)

#print axioms Track.stick
#print axioms Track.no_return
end
end SigmaTrack3
