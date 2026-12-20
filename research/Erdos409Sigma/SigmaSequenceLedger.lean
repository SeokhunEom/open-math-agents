import SigmaSequenceExtend

/-! A transition may refer to an arbitrary set of parameters and the primes chosen strictly earlier. -/

namespace SigmaSequence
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

def desk (S : Set (U u)) (x : I → U u) (i : I) :=
  adjoin ℚ (S ∪ x '' Set.Iio i)

def stage (S : Set (U u)) (x : I → U u) (i : I) :=
  line (desk S x i) (x i)

def prescribe (u : Ultrafilter ℕ) (S : Set (U u)) (Q R : I → ℕ → ℕ)
    (i : I) := Replaces (desk S (primes u Q) i) (Q i) (R i)

structure Ledger (M : ℕ → ℕ) (S : Set (U u)) (B Q R Y P : I → ℕ → ℕ) : Prop where
  entries : ∀ i,Cells u M (B i) (Q i) (R i) (Y i) (P i)
  known : ∀ i,source (N u (B i)) (N u (Q i)) (N u (R i))∈(desk S (primes u Q) i).acl
  partner : ∀ i,N u (R i)∈stage S (primes u Q) i
  fresh : ∀ i,N u (Q i)∉(desk S (primes u Q) i).acl ∧
    N u (B i)∉(desk S (primes u Q) i).acl ∧ N u (R i)∉(desk S (primes u Q) i).acl

lemma mono (h : S⊆T) (x : I → U u) (i : I) : desk S x i ≤ desk T x i :=
  adjoin.mono ℚ _ _ (Set.union_subset_union_left _ h)

lemma at_set (S : Set (U u)) (x : I → U u) (i : I) :
    stage S x i=cl (S ∪ (x '' Set.Iio i ∪ {x i})) := by
  rw [stage,desk,line,adjoinSet_eq,←adjoin_union,Set.union_assoc]

#print axioms desk
#print axioms stage
#print axioms prescribe
#print axioms Ledger
#print axioms mono
#print axioms at_set
end
end SigmaSequence
