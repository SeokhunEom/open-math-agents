import SigmaShortRankTransport
import SigmaShortRankLeast
import SigmaShortRankDiagonal
import SigmaShortRankRelation

/-! A linear relation on a label below the stable dimension budget descends to the unlabelled tables. -/

namespace SigmaShortRank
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
open SigmaLinear hiding rational
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
variable {I J T B : Type} {c : ℕ → J} {b : ℕ → B} {d k m r : ℕ}
variable {z : T → U u} {x : I → U u} {S : Set (U u)}
variable [Fintype I] {y : ℕ → I → ℚ}

lemma drop (h : ∀ k,∃ (J : Type) (c : ℕ → J),Short k u N c ∧
    ¬LinearIndependent (pool l c) (vector u y)) :
    ¬ LinearIndependent (Tables l) (vector u y) := by
  have e (k : ℕ) : ∃ f : ℕ → I → ℚ,Short (k*2) u N f ∧ ∀ᶠ i in u,Annuls y i (f i) := by
    obtain ⟨J,c,m,j⟩ := h (k*2*2)
    obtain ⟨f,a,b⟩ := dep_iff.mp j
    exact ⟨f,forget m a,b⟩
  choose f a b using e
  exact (dep_iff (l:=l) (c:=plain)).mpr (diagonal l f a (Annuls y) b)

omit [Fintype I] in
lemma restrict (s : pool l b ≤ pool l c) (h : LinearIndependent (pool l c) x) :
    LinearIndependent (pool l b) x := by
  let E := (pool l c).toIntermediateField (K:=pool l b) (fun t => s t.2)
  change LinearIndependent E x at h
  apply h.restrict_scalars
  simp_rw [Algebra.smul_def,mul_one]
  exact (algebraMap (pool l b) E).injective

theorem Robust.descend (e : Robust l S k) (v : ∀ i,vector u y i∈S)
    (h : Short k u N b) (m : ¬ LinearIndependent (pool l b) (vector u y)) :
    ¬LinearIndependent (Tables l) (vector u y) := by
  apply drop
  intro r
  obtain ⟨J,c,hc,T,z,s,g⟩ := e r
  refine ⟨_,c,hc,?_⟩
  intro a
  apply m
  have f : pool l b ≤ pool l (both c b) := pool_le l Prod.snd (fun _ => rfl)
  have j : pool l c ≤ pool l (both c b) := pool_le l Prod.fst (fun _ => rfl)
  exact restrict f (transport j (g b h) (fun i => mem_acl.mp (s _ (v i))) a)

#print axioms drop
#print axioms restrict
#print axioms Robust.descend
end
end SigmaShortRank
