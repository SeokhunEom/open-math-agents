import SigmaFourthCapBounds

/-! Any finite choice of coordinates occurs in a fixed bounded interval of indices. -/

namespace SigmaFourthCap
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
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)

def pick (t : Track d e u N) (p : ℤ × Bool) (i : ℕ) :=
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

#print axioms Track.available
#print axioms Track.bound
end
end SigmaFourthCap
