import SigmaWidePathRank

/-! Long balanced chains whose states avoid every fixed power-saving list at every position. -/

namespace SigmaTrack
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaWidePath (Track suffix SmallChain)
open SigmaCorrespondence (Linear Both)
open SigmaRecurrence (atStep Follows)
variable {A T : ℕ → ℕ → ℕ} {d e m n j : ℕ} {a q r b z M p k : ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v : ℤ}

def Good (N M : ℕ) (a q : ℕ → ℕ) :=
  Chain N (4*M+4) a q ∧ ∀ j ≤ 4*M+4,a j^9 ≤ N^10 ∧ q j^9 ≤ N^10

structure Series (u : Ultrafilter ℕ) (N : ℕ → ℕ) where
  M : ℕ → ℕ
  A : ℕ → ℕ → ℕ
  Q : ℕ → ℕ → ℕ
  long : Tendsto M u atTop
  good : ∀ᶠ i in u,Good (N i) (M i) (A i) (Q i)
  broad : ∀ p : ℕ → ℕ,(∀ᶠ i in u,p i≤4*M i+4) →
    Broad u N (fun i => A i (p i)*Q i (p i)^2)

def Interior (M p : ℕ → ℕ) (u : Ultrafilter ℕ) := ∀ᶠ i in u,M i ≤ p i ∧ p i ≤ 2*M i

def atZ (p : ℕ → ℕ) (v : ℤ) (i : ℕ) := ((p i : ℤ)+v).toNat

def word (A : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (v : ℤ) (i : ℕ) := A i (atZ p v i)

lemma Interior.room (h : Interior M p u) (g : Tendsto M u atTop) (v : ℤ) :
    ∀ᶠ i in u,0 ≤ (p i : ℤ)+v ∧ atZ p v i ≤ 3*M i := by
  filter_upwards [h,g.eventually (eventually_ge_atTop v.natAbs)] with i a b
  unfold atZ
  omega

lemma word_suffix (A : ℕ → ℕ → ℕ) (i : ℕ) (h : 0 ≤ (p i : ℤ)+v) :
    suffix (word A p) v i=fun j => A i (atZ p v i + j) := by
  funext j
  simp only [suffix,word,atZ]
  congr 1
  omega

#print axioms Interior.room
#print axioms word_suffix
end
end SigmaTrack
