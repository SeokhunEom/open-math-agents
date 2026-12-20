import SigmaFreshLocal
import SigmaFreshCoordinates

/-! On any sufficiently short time scale a comparable prime threshold works throughout the sampled block. -/

namespace SigmaFresh
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}
open SigmaGaps (Population first pos cut)
open SigmaRewind (Series)
open SigmaVojta.Orbit (Chain)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {X₀ A Q : ℕ → ℕ → ℕ} {a₁ q₁ x x' : ℕ}

abbrev arr (X : ℕ → ℕ → ℕ) (p : ℕ → ℕ) := fun i => left (X i) (p i)
abbrev bases (X : ℕ → ℕ → ℕ) (p : ℕ → ℕ) := fun i => right (X i) (p i)

def Across (u : Ultrafilter ℕ) (J p M : ℕ → ℕ) (X : ℕ → ℕ → ℕ) :=
  ∀ᶠ i in u,Holds (J i) (8*M i+8) (X i) (start p M i)

lemma Family.supply (z : Family u N p X₀) (h : Dash u N M) :
    ∃ J,Close u N J ∧ Across u J p M X₀ := by
  obtain ⟨J,c,e⟩ := z.choose h
  refine ⟨J,c,?_⟩
  filter_upwards [z.inside h,c.top.eventually (eventually_ge_atTop 3),z.fifth c,e] with i y g l t
  exact realize (z.orbit i) (z.miss i) g (((z.orbit i).inc.monotone y.2).trans l) t

lemma Family.evasion (z : Family u N p X₀) (c : Close u N J)
    (h : Dash u N M) (e : Across u J p M X₀)
    (k : ℕ) (V : ℕ → Finset ℕ) (v : ∀ᶠ n in atTop,(V n).card^(k+1) ≤ n^k) :
    ∀ᶠ i in u,∀ j ≤ 8*M i+8,
      arr X₀ (start p M) i j*bases X₀ (start p M) i j^2∉V (J i) := by
  have w : Dash u N (fun i => 8*M i+8) :=
    (length z.pop.top h).mono (.of_forall fun _ => Nat.le_add_right _ _)
  have f := SigmaRepeat.allShort (S:=fun i j => X₀ i (start p M i+j)∉V (J i))
    (fun _ r => z.wide c h r k V v) w
  filter_upwards [e,f] with i y g
  intro j d
  unfold arr bases
  rw [←y.2 j d]
  exact g j d

#print axioms Family.supply
#print axioms Family.evasion
end
end SigmaFresh
