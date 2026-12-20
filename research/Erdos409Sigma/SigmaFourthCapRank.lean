import SigmaFourthCapAvailable
import SigmaFourthCapExchange

/-! A single six-variable polynomial relation bounds the linear rank for intervals of all lengths. -/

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

abbrev rankLimit (e : ℕ) := SigmaLinear.limit 6 (budget e) 5

lemma Track.dependent (l : Tendsto N u atTop) (g : Fin (rankLimit e) → ℤ × Bool) :
    ¬LinearIndependent (constants l) (fun j => variableAt u (pick t (g j))) := by
  intro z
  obtain ⟨v,k,w⟩ := t.available g
  obtain ⟨p,n,r⟩ := SigmaRank.polynomial k
  let y := fun i j => (pick t (g j) i:ℤ)
  have h : ∀ᶠ i in u,∀ e : Fin 6 → Fin (rankLimit e),
      MvPolynomial.eval (SigmaLinear.rational (y i) ∘ e) p=0 := by
    filter_upwards [t.run v (k+1),l.eventually (eventually_ge_atTop 256)] with i c b
    intro e
    simpa only [SigmaLinear.rational,Function.comp_def,y,Nat.cast_zero,sub_zero,Int.cast_natCast]
      using r b c.1 c.2 (fun j => pick t (g (e j)) i) (fun _ => 0)
        (fun j => w _ _) (fun _ => Or.inl rfl)
  obtain ⟨j,b,e₁⟩ := SigmaLookup.linear l (budget e) (by decide : 0 < 5) y (t.bound g) p n h
  apply e₁
  simp only [y,Int.cast_natCast]
  have a (i : Fin (rankLimit e)) : variableAt u (pick t (g i))∈t.surface v l := by
    have x := t.inside v l (g i).1 (g i).2
    cases e : (g i).2
    · rw [show pick t (g i) = t.Q (g i).1 by funext j;simp [pick,e]]
      simpa [pair,e] using x
    rw [show pick t (g i) = t.A (g i).1 by funext j;simp [pick,e]]
    simpa [pair,e] using x
  exact SigmaTables.transport (t.generic v l j b) (fun i => mem_acl.mp (a i)) z

#print axioms Track.dependent
end
end SigmaFourthCap
