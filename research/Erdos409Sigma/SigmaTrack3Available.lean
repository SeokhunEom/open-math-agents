import SigmaTrack3Types

/-! Each finite sample lies in a fixed finite piece of the track. -/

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
variable (t : Track u N) (v : ℤ)

lemma Track.caps :
    ∀ᶠ i in u,t.A v i ≤ N i^5 ∧ t.Q v i ≤ N i^5 :=
  by
    filter_upwards [t.chain v] with i h
    obtain ⟨p,q,_,_,_,_,_,b⟩ := h.1 0 (by decide)
    simpa only [suffix,Nat.cast_zero,add_zero] using
      SigmaWide.primes (N:=N i) ⟨p,q,b⟩

def pick (t : Track u N) (p : ℤ × Bool) (i : ℕ) :=
  if p.2 then t.A p.1 i else t.Q p.1 i

lemma Track.available [Finite I] (g : I → ℤ × Bool) :
    ∃ v : ℤ,∃ k : ℕ,∀ i j,
      SigmaRank.Available k (suffix t.Q v i) (suffix t.A v i) (pick t (g j) i) := by
  obtain ⟨s,b⟩ := (Set.finite_range fun j => (g j).1).bddBelow
  obtain ⟨r,a⟩ := (Set.finite_range fun j => (g j).1).bddAbove
  refine ⟨s,(r-s).toNat,?_⟩
  intro i j
  have y : s≤(g j).1 := b (Set.mem_range_self j)
  have z : (g j).1≤r := a (Set.mem_range_self j)
  refine Or.inr ⟨((g j).1-s).toNat,by omega,?_⟩
  unfold pick suffix
  rw [show s+(((g j).1-s).toNat:ℤ)=(g j).1 by omega]
  split
  · exact .inr (.inl rfl)
  exact .inl rfl

lemma Track.bound [Finite I] (g : I → ℤ × Bool) :
    ∀ᶠ i in u,SigmaLinear.Box (N i^5) (fun j => (pick t (g j) i:ℤ)) := by
  apply eventually_all.mpr
  intro j
  filter_upwards [t.caps (g j).1] with i h
  rw [Int.abs_natCast]
  apply Int.ofNat_le.mpr
  unfold pick
  split
  · exact h.1
  exact h.2

lemma Track.bounded (l : Tendsto N u atTop) (p : ℤ × Bool) :
    variableAt u (pick t p)∈small (rate_top l) := by
  apply SigmaDouble.nat_small l
  filter_upwards [t.caps p.1] with i h
  unfold pick
  split
  · exact h.1
  exact h.2

#print axioms Track.available
#print axioms Track.bound
#print axioms Track.bounded
end
end SigmaTrack3
