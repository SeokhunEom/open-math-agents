import SigmaTinySplit
import SigmaTableFactorClear
import SigmaTableFactorSquare
import SigmaQuintMove

/-! Only two small fractions can occur when a rational square divides a product of prime shape. -/

namespace SigmaPin
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaGenericPair (variableAt)
open SigmaTables (constants plain)
open SigmaLookup (Short lookup on_label)
open SigmaWidePath (Tables)
open SigmaTiny (Thin)
variable {u : Ultrafilter ℕ} {N K L : ℕ → ℕ} {l : Tendsto N u atTop}
variable {T : Set (U u)} {x y z : U u} {a q : ℕ → ℕ} {k : ℕ}

lemma classify {x y : ℚ} {K a q : ℕ} (p : a.Prime) (r : q.Prime)
    (e : x*y^2 = (a:ℚ)*q^2) (j : x.den ≤ K) (g : y.den ≤ K) :
    Thin (K^2) y ∨ Thin (K^2) (y/q) := by
  have w := SigmaTableFactor.discard p (SigmaTableFactor.clear e)
  have v : y ≠ 0 := by
    intro h
    have a₁ := p.pos
    have q₁ := r.pos
    rw [h,zero_pow (by decide : 2≠0),mul_zero] at e
    exact (by positivity : 0 < (a:ℚ)*q^2).ne e
  exact SigmaTiny.split r v w (Nat.mul_pos x.den_pos y.den_pos)
    (by rw [sq];exact Nat.mul_le_mul j g) (g.trans (Nat.le_self_pow (by decide) _))

def Narrow (u : Ultrafilter ℕ) (K : ℕ → ℕ) (x : U u) :=
  ∀ᶠ i in u,Thin (K i^2) (x.rep i)

lemma narrow {r : ℕ → ℚ} (h : liftQ u r=x) :
    Narrow u K x ↔ ∀ᶠ i in u,Thin (K i^2) (r i) := by
  unfold Narrow
  rw [←h]
  exact eventually_congr ((eventually_rep_mk u r).mono fun i b => by rw [b])

#print axioms classify
#print axioms narrow
end
end SigmaPin
