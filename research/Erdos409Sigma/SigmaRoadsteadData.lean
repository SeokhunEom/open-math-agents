import SigmaRoadsteadAll
import SigmaTarnAll
import SigmaShoalFlowAll

/-! Data of a projected three-prime input below the seventh power. -/

namespace SigmaRoadstead
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ}

structure Clean (l : Tendsto M u atTop) (V a q r : ℕ → ℕ) : Prop where
  broad : SigmaTables.Broad u M V
  eq : N u V=SigmaContact.source (N u a) (N u q) (N u r)
  hi : SigmaChestnut.level M (N u V)<7
  pa : ∀ᶠ i in u,M i≤ a i ∧ a i<M i^6
  pq : ∀ᶠ i in u,M i≤ q i ∧ q i<M i^6
  pr : ∀ᶠ i in u,M i≤ r i ∧ r i<M i^6
  sq : SigmaChestnut.level M (N u q)<3/2 → N u V∉SigmaDune.base l q
  sr : SigmaChestnut.level M (N u r)<3/2 → N u V∉SigmaDune.base l r

#print axioms Clean.mk

end
end SigmaRoadstead
