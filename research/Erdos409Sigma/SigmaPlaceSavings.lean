import SigmaPlaceSelect

/-! Convert uniform avoidance over subpower tables into a simultaneous power saving for short lists. -/

namespace SigmaPlace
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
variable {I J : Type} {R : ℕ → I → J → Prop}
open SigmaCofactor (compact SmallLists)

lemma small_of_chosen [Nonempty J]
    (l : Tendsto N u atTop) {d : ℕ → ℕ} (t : Tendsto d u atTop)
    {V : ℕ → Finset J} {x : ℕ → I} (h : ∀ᶠ i in u,chosen V R (N i) (d i) (x i)) :
    ∃ y : ℕ → J,Small u N plain y ∧ ∀ᶠ i in u,R (N i) (x i) (y i) := by
  choose! y b r using fun i (p : chosen V R (N i) (d i) (x i)) => p.2
  refine ⟨y,?_,h.mono fun i p => r i p⟩
  intro k
  refine ⟨fun n _ => if (V n).card^k ≤ n then V n else ∅,?_,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n p
    intro _
    split
    · assumption
    exact (pow_le_one₀ (by omega) (show (∅ : Finset J).card≤1 by simp)).trans p
  filter_upwards [h,l.eventually (eventually_gt_atTop 0),t.eventually (eventually_ge_atTop k)]
    with i p a e
  simp only [raise e a p.1,↓reduceIte]
  exact b i p

theorem savings [Countable I] [Nonempty I] [Nonempty J]
    (h : ∀ {u : Ultrafilter ℕ} {N : ℕ → ℕ} {x : ℕ → I} {y : ℕ → J},
      Tendsto N u atTop → Broad u N x → Small u N plain y → ¬∀ᶠ i in u,R (N i) (x i) (y i)) :
    saving R := by
  by_contra t
  obtain ⟨V,g⟩ := select_lists t
  obtain ⟨u,N,d,x,l,p,a,k⟩ := SigmaCofactor.compact _ g
  obtain ⟨y,b,r⟩ := small_of_chosen l p k
  exact h l a b r

#print axioms small_of_chosen
#print axioms savings
end
end SigmaPlace
