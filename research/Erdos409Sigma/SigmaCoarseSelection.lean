import SigmaCoarseDigits
import SigmaCoarseName
import SigmaCoarseRound

/-! Select one table representative from a family of increasingly tight p-adic approximations. -/

namespace SigmaCoarse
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}

theorem can_round (a : ℕ → ℚ)
    (h : ∀ k : ℕ,0< k → ∃ (b : ℕ → ℚ) (j : ℕ → ℕ), Small u N plain b ∧
      Small u N plain j ∧ ∀ᶠ i in u,(p^(j i))^k ≤ N i ∧
        padicNorm p (a i-b i) ≤ (p:ℚ)^j i) :
    Small u N plain (fun i => roundAt p (a i)) := by
  apply name
  intro k w
  obtain ⟨b,j,c,t,g⟩ := h k w
  refine ⟨_,(c.pair t).map (fun v (m : ℕ) => roundAt p (v.1+m/(p:ℚ)^v.2)),?_⟩
  filter_upwards [g] with i s
  obtain ⟨m,v,r⟩ := nearby s.2
  exact ⟨m,(Nat.pow_le_pow_left v k).trans s.1,
    same (by rw [←sub_sub];exact r)⟩

theorem within (l : Tendsto N u atTop) (p : ℕ) [Fact p.Prime] (x : A p l) :
    ∃ b : ℕ → ℚ,Small u N plain b ∧
      ∀ᶠ i in u,padicNorm p (x.val.rep i-b i) ≤ 1 := by
  obtain ⟨j,t,v⟩ := repr x
  refine ⟨_,can_round x.val.rep (p:=p) ?_,.of_forall fun i => rounded p _⟩
  intro k _
  refine ⟨fun _ => 0,j,table u N plain (fun _ _ => 0),t.narrow.small l,?_⟩
  filter_upwards [t k,v] with i a s
  exact ⟨a,by rw [sub_zero];exact s⟩

#print axioms can_round
#print axioms within
end
end SigmaCoarse
