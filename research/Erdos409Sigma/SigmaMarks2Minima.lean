import SigmaMarks2Forward

/-! At least one of any three successive minimum coordinates is not on a subpower list. -/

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

abbrev Track.lowest (t : Track u N) (v : ℤ) := fun i => min (t.Q v i) (t.A v i)

lemma Track.no_three (t : Track u N) (v : ℤ) (l : Tendsto N u atTop)
    (a : Small u N plain (t.lowest v))
    (b : Small u N plain (t.lowest (v+1)))
    (c : Small u N plain (t.lowest (v+1+1))) : False := by
  obtain ⟨M,w⟩ := SigmaThreeMin.list_bound (2*(1+1)) (by decide)
  choose! P e m using fun n (s : M≤n) (z : ℕ × ℕ × ℕ) => w n s z.1 z.2.1 z.2.2
  obtain ⟨V,y,f⟩ := (a.pair (b.pair c)) (1+1)
  have h : ∀ᶠ n in atTop,((V n ()).biUnion (P n)).card^(2*1+1+1)≤n^(2*1+1) := by
    filter_upwards [y,eventually_ge_atTop M] with n j r
    apply SigmaPairTarget.union_bound (P n) _ (e n r)
    simpa only [pow_one] using j ()
  obtain ⟨i,n,d,o,p,q,r,s,x⟩ := ((l.eventually (eventually_ge_atTop M)).and
    ((t.pairs v _ _ h).and (f.and ((t.single v).and ((t.single (v+1)).and
      ((t.single (v+1+1)).and ((t.step v).and (t.step (v+1))))))))).exists
  apply d
  have z₀ : SigmaCofactor.start (suffix t.Q v) (suffix t.A v) 0 i=(t.Q v i,t.A v i) := by simp [SigmaCofactor.start,suffix]
  rw [z₀]
  exact mem_biUnion.mpr ⟨_,o,m (N i) n _ _ _ _ _ _ _ p.2.1 p.1 q.2.1 q.1 r.2.1 r.1
    p.2.2.2.1 p.2.2.1 q.2.2.2.1 q.2.2.1 r.2.2.2.1 r.2.2.1
    p.2.2.2.2.1 q.2.2.2.2.1 r.2.2.2.2.1 q.2.2.2.2.2 r.2.2.2.2.2 s.eq x.eq rfl rfl rfl⟩

#print axioms Track.no_three
end
end SigmaTrack3
