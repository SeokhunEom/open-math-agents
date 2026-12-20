import SigmaFortSummable

/-! Positive earnings at each step imply countability without a common positive lower bound. -/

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

def Active (l : Tendsto M u atTop) (E : IntermediateField ℚ (U u)) (a : U u) :=
  a∈small (rate_top l) ∧ a≠0 ∧
  ∃ (D : Derivation ℚ (U u) (U u)) (r : ℝ),(∀ t∈E,D t=0) ∧ D a=a ∧ 0< r ∧
    Earns M (line E a) D r

theorem countable [WellFoundedLT I] (g : Fuel l S v)
    (h : ∀ i,Active l (desk S x i) (x i)) : Countable I := by
  choose d p b n e a using fun i => (h i).2.2
  choose f m nz k r using a
  have t : Track l S x d p f :=
    ⟨fun i => (h i).1,fun i => (h i).2.1,b,n,fun i => (e i).le,m,nz,k,r⟩
  exact t.countable g e

#print axioms Active
#print axioms countable
end
end SigmaFort
