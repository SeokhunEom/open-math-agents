import SigmaSequenceCompress

/-! Use a root-sized list to read every coordinate outside a finite prefix from a common label. -/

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

open SigmaLookup (Short lookup on_label)
open SigmaParcel (read length)

lemma bound (g : 0< n) (e : length k≤(1/((m:ℝ)+1))*log n) :
    (k+1)^(m+1)≤ n := by
  have a : 0<(n:ℝ) := by positivity
  have b : 0<((k+1:ℕ):ℝ) := by positivity
  have f : (0:ℝ)<(m:ℝ)+1 := by positivity
  rw [one_div,inv_mul_eq_div] at e
  have h := (le_div_iff₀' f).mp e
  have z : log (((k+1)^(m+1):ℕ):ℝ)≤ log n := by
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_succ]
    exact h
  exact_mod_cast (Real.log_le_log_iff (by positivity) a).mp z

theorem label (l : Tendsto M u atTop) {x : ℕ → U u}
    (t : Fits M (1/((m:ℝ)+1)) x) :
    ∃ L : ℕ → ℕ,Short (m+1) u M L ∧
      ∀ i,x i∈lookup l L := by
  obtain ⟨L,b,g⟩ := t
  refine ⟨L,⟨fun n => range (Nat.nthRoot (m+1) n),?_,?_⟩,?_⟩
  · exact .of_forall fun n => by rw [card_range];exact Nat.pow_nthRoot_le (.inl (by omega))
  · filter_upwards [b,l.eventually (eventually_gt_atTop 0)] with j h p
    exact mem_range.mpr ((Nat.le_nthRoot_iff (by omega : m+1≠0)).mpr (bound p h))
  intro i
  rw [←g i]
  exact on_label l L (fun _ => read i)

#print axioms bound
#print axioms label
end
end SigmaSequence
