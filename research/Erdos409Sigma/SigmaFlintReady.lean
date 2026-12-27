import SigmaFlintFull
import SigmaOutcropSix

/-! One prime occurs to the fourth power and one to the second power. -/

namespace SigmaFlint
noncomputable section
open Filter ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat Classical

def Ready : Prop :=
  ∀ {u : Ultrafilter ℕ} {M : ℕ → ℕ} {w k : ℕ} {P Q : Polynomial ℚ}
    {q a c y b : ℕ → ℕ},Transition u M w k P Q q a c y b →
    Tendsto M u atTop → Exceptional u k q a c y b

structure Mixed (M X Y a q r y b : ℕ) : Prop where
  pa : a.Prime
  pq : q.Prime
  pr : r.Prime
  aq : a≠q
  ar : a≠r
  qr : q≠r
  la : M< a
  lq : M< q
  lr : M< r
  input : X=a*q^4*r^2
  cap : X≤ M^9
  step : Y+1=σ 1 X
  py : y.Prime
  high : M≤ y
  pos : 0< b
  output : Y=b*y^2

#print axioms Ready
#print axioms Mixed.mk

end
end SigmaFlint

