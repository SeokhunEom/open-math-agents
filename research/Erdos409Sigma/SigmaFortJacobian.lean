import SigmaFortWitness

/-! The simultaneous determinant estimate bounds the sum of normalized charges in a finite track. -/

namespace SigmaFort
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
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

open SigmaQuota (Wins Earns Slot normalized act base value)
open SigmaVolumeModel (Coordinates Hull)
open SigmaSequence (stage desk Fuel)
open SigmaRank (ld)
open ArithmeticJacobian
variable {f : I → Slot → U u} {d : I → Derivation ℚ (U u) (U u)}
variable {D : A ⊕ I → Derivation ℚ (U u) (U u)} {p : I → ℝ}

variable [Fintype I] [Fintype A]

lemma Track.estimate (h : Track l S x d p f) (g : Fuel l S v) (e : Set.range z⊆S)
    (a : Coordinates (Sum.elim z x) D) (m : ∀ i j,f i j∈fieldAt z x i) (r : 0<ε) :
    ∀ᶠ n in u,(∑ i,p i)*rate M n - (∑ j,SigmaUltralog.cost ((z j).rep n)) ≤ charge ℚ ℚ + ε*rate M n := by
  let q := fun i j => ld (d i) (f i j)
  have b : ∀ j,Sum.elim z x j∈small (rate_top l) := by
    rintro (j|j)
    · exact g.1 _ (e ⟨j,rfl⟩)
    exact h.limited j
  have w : SigmaIncline.Along D x f q := by
    have t : q=fun i j => ld (act x D i) (f i j) :=
      funext fun i => funext fun j => (h.agree e a i j (m i j)).symm
    rw [t]
    exact SigmaQuota.along a m
  have k := SigmaIncline.estimate (rate_top l) a b
    (fun i j => SigmaQuota.inside i (m i j)) h.nonzero h.active w r
  filter_upwards [k,eventually_all.mpr h.score] with n t y
  choose c u z using y
  apply le_trans _ (t c z)
  rw [Finset.sum_mul]
  exact sub_le_sub (sum_le_sum fun i _ => u i) le_rfl

#print axioms Track.estimate
end
end SigmaFort
