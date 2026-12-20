import SigmaShortRankBound
import SigmaTrack3Available

/-! Use the stable dimension threshold and a common relation on all six-coordinate selections. -/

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
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
open SigmaTripleStep (space chart Free Independent Cap Limited)
open SigmaJac3 (triple)
open SigmaTables (coords)
open SigmaThreeMin (Step)
variable {v w : ℤ}
open SigmaPlace (prime_nz place table_mem)
open SigmaTables (ringAt)
variable {t : Track u N} (g : t.Full l) (v : ℤ)

open SigmaShortRank (Robust robust pool promote)
abbrev rankLimit (k : ℕ) := SigmaLinear.limit 6 k 5

abbrev Track.set (t : Track u N) := Set.range (fun j => variableAt u (pick t j))

lemma Track.Full.robust (g : t.Full l) : ∃ k,Robust l t.set k := by
  apply SigmaShortRank.robust (z:=t.triad 0)
  rintro _ ⟨w,rfl⟩
  change variableAt u (pick t w)∈t.field 0 l
  by_cases h : w.2=true
  · rw [show pick t w=t.A w.1 by funext i;simp [pick,h]]
    exact g.inside 0 w.1 0
  rw [show pick t w=t.Q w.1 by funext i;simp [pick,h]]
  exact g.inside 0 w.1 1

lemma Track.dependent (t : Track u N) (e : Robust l t.set m) (g : Fin (rankLimit m) → ℤ × Bool) :
    ¬LinearIndependent (constants l) (fun j => variableAt u (pick t (g j))) := by
  intro z
  obtain ⟨v,k,w⟩ := t.available g
  obtain ⟨p,n,r⟩ := SigmaRank.polynomial k
  let y := fun i j => (pick t (g j) i:ℤ)
  have h : ∀ᶠ i in u,∀ e : Fin 6 → Fin (rankLimit m),
      MvPolynomial.eval (SigmaLinear.rational (y i) ∘ e) p=0 := by
    filter_upwards [t.run v (k+1),l.eventually (eventually_ge_atTop 256)] with i c b
    intro e
    simpa only [SigmaLinear.rational,Function.comp_def,y,Nat.cast_zero,sub_zero,Int.cast_natCast]
      using r b c.1 c.2 (fun j => pick t (g (e j)) i) (fun _ => 0)
        (fun j => w _ _) (fun _ => Or.inl rfl)
  obtain ⟨j,b,o⟩ := SigmaLookup.linear l m (by decide : 0 < 5) y (t.bound g) p n h
  apply o
  simp only [y,Int.cast_natCast]
  exact e.preserve (fun i => ⟨g i,rfl⟩) b (promote l (fun i => t.bounded l (g i)) z)

#print axioms Track.Full.robust
#print axioms Track.dependent
end
end SigmaTrack3
