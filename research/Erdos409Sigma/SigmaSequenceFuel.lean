import SigmaSequenceLedger

/-! Account for the entire starting set by an upper bound on the costs of its finite independent subsets. -/

namespace SigmaSequence
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta hiding ratio
open SigmaUltralog hiding source
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaLookup (rate rate_top)
open Real (log)
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {n k m j : ℕ} {ε δ C : ℝ}
open IntermediateField OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaTri (cl prior)
open SigmaContact (source output G)
open SigmaQuota (earlier fieldAt line Replaces Cells Family primes enters lower)
open SigmaParcel (Affordable Budget Fits price available)
variable {I A : Type} [LinearOrder I]
variable {S T W : Set (U u)} {x c : I → U u} {z : A → U u}
variable {Q R B Y P : I → ℕ → ℕ} {E F : IntermediateField ℚ (U u)}
variable {a b : U u} {q r : ℕ → ℕ} {v : ℝ}

def Fuel (l : Tendsto M u atTop) (S : Set (U u)) (v : ℝ) :=
  (∀ a∈S,a∈small (rate_top l)) ∧
  ∀ {A : Type} [Fintype A] {z : A → U u},Set.range z⊆S →
    AlgebraicIndependent ℚ z → ∀ δ : ℝ,0<δ →
    ∀ᶠ j in u,(∑ i,cost ((z i).rep j)) ≤ (v+δ)*rate M j

lemma zero_fuel (l : Tendsto M u atTop) : Fuel l (SigmaLookup.Base l) 0 := by
  refine ⟨fun _ h => little_le _ h,?_⟩
  intro A _ z a g δ d
  have h (i : A) : Tiny u (rate M) (fun j => cost ((z i).rep j)) := by
    have p := mem_little.mp (show z i∈SigmaLookup.Base l from a ⟨i,rfl⟩)
    have n : ∀ᶠ j in u,(z i).rep j≠0 :=
      mk_ne_zero.mp (show liftQ u (z i).rep≠0 by rw [mk_rep];exact g.ne_zero i)
    apply (p.mul (rate_top l) (by norm_num : (0:ℝ)≤2)).mono
    exact n.mono fun j r => by simpa only [pow_one] using cost_pow r 1
  rw [zero_add]
  exact Tiny.sum (rate_top l) univ (fun i j => cost ((z i).rep j)) (fun i _ => h i) δ d

lemma Fuel.restrict (h : Fuel l S v) (s : T⊆S) : Fuel l T v :=
  ⟨fun b g => h.1 b (s g),fun e i => h.2 (e.trans s) i⟩

#print axioms Fuel
#print axioms zero_fuel
#print axioms Fuel.restrict
end
end SigmaSequence
