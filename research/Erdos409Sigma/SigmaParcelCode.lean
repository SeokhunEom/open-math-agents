import SigmaParcelList

/-! An unbounded number of letters fits into one label when each fixed initial block fits with slack. -/

namespace SigmaParcel
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaLookup (rate rate_top)
open Real (log)
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {n k m j : ℕ} {ε δ C : ℝ}

def Fits (M : ℕ → ℕ) (δ : ℝ) (x : ℕ → U u) :=
  ∃ b : ℕ → ℕ,(∀ᶠ j in u,length (b j)≤δ*rate M j) ∧
    ∀ i,liftQ u (read i ∘ b)=x i

theorem collect (l : Tendsto M u atTop) (x : ℕ → U u) (e : 0<δ)
    (h : ∀ n : ℕ,∀ᶠ j in u,(∑ i∈range n,height ((x i).rep j)) ≤ δ/12*rate M j) :
    Fits M δ x := by
  let z := fun j i => (x i).rep j
  let good := fun j n => length (code n (z j)) ≤ δ*rate M j
  have a (n : ℕ) : ∀ᶠ j in u,good j n := by
    have p : 0<δ/2 := by positivity
    filter_upwards [h n,Tiny.const (rate_top l) (n*overhead) _ p] with j h' c
    apply (bill n (z j)).trans
    dsimp only [z]
    linarith only [h',c]
  let K := fun j => Nat.findGreatest (good j) (M j)
  refine ⟨fun j => code (K j) (z j),?_,?_⟩
  · exact (a 0).mono fun j t => Nat.findGreatest_spec (Nat.zero_le (M j)) t
  intro i
  rw [←mk_rep (x i)]
  apply mk_eq_mk.mpr
  filter_upwards [a (i+1),l.eventually (eventually_gt_atTop i)] with j t b
  exact exact_at (z j) (show i< K j from Nat.le_findGreatest b t)

#print axioms Fits
#print axioms collect
end
end SigmaParcel
