import SigmaWidePathEvaluate

/-! A family with broad states at every fixed position on a two-sided index set. -/

namespace SigmaWidePath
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
open SigmaTables (exps expansion witness)
open SigmaCorrespondence (Triple Path)
open SigmaBranch (Form inputAt)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form} {f : ℕ → Rule}

def suffix (A : ℤ → ℕ → ℕ) (j : ℤ) (i k : ℕ) := A (j+k) i

def SmallChain (N : ℕ) (a q : ℕ → ℕ) :=
  Chain N 4 a q ∧ ∀ k ≤ 3,a k^9 ≤ N^10 ∧ q k^9 ≤ N^10

structure Track (u : Ultrafilter ℕ) (N : ℕ → ℕ) where
  A : ℤ → ℕ → ℕ
  Q : ℤ → ℕ → ℕ
  broad : ∀ j,Broad u N (fun i => A j i*Q j i^2)
  chain : ∀ j,∀ᶠ i in u,SmallChain (N i) (suffix A j i) (suffix Q j i)

variable (t : Track u N) (v : ℤ)

lemma Track.three :
    ∀ᶠ i in u,Chain (N i) 3 (suffix t.A v i) (suffix t.Q v i) :=
  (t.chain v).mono fun _ h => ⟨fun i _ => h.1.1 i (by omega),fun i _ => h.1.2 i (by omega)⟩

lemma Track.cap (j : ℕ) (h : j≤2) :
    narrow u N (suffix t.A v) (suffix t.Q v) j :=
  ⟨(t.chain v).mono fun _ g => ⟨(g.1.1 j (by omega)).1.pos,(g.2 j (by omega)).1⟩,
   (t.chain v).mono fun _ g => ⟨(g.1.1 j (by omega)).2.1.pos,(g.2 j (by omega)).2⟩⟩

lemma Track.pairs : Broad u N (start (suffix t.Q v) (suffix t.A v) 0) := by
  apply (t.broad v).map SigmaStateRules.asState
  exact Eventually.of_forall fun i => by simp [suffix,SigmaStateRules.asState]

#print axioms Track.three
#print axioms Track.cap
#print axioms Track.pairs
end
end SigmaWidePath
