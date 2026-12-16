import SigmaTablesBroad

/-! If no sufficiently large subset is sparse, peel a logarithmic list of hypersurfaces. -/

namespace SigmaTables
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
open MvPolynomial SigmaPaint
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ}
variable {f : ℕ → H → ℕ} {p : MvPolynomial H ℚ} {V : ℕ → Finset (MvPolynomial H ℚ)}

def points (f : ℕ → H → ℕ) (N : ℕ → ℕ) (X : Set ℕ) (m n : ℕ) :=
  (Fintype.piFinset fun _ : H => range (n^m)).filter fun v =>
    ∃ i∈X,N i=n ∧ f i=v

lemma points_size (X : Set ℕ) (n m : ℕ) :
    (points f N X m n).card ≤ n^(m*Fintype.card H) := by
  apply (card_filter_le ..).trans
  simp [Fintype.card_piFinset,pow_mul]

lemma points_hit {X : Set ℕ} (w : X∈u)
    (b : ∀ᶠ i in u,∀ j,f i j<N i^m) : ∀ᶠ i in u,f i∈points f N X m (N i) := by
  filter_upwards [Ultrafilter.mem_coe.mpr w,b] with i e h
  exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => mem_range.mpr (h j),i,e,rfl,rfl⟩

def vanishes (p : MvPolynomial H ℚ) (x : H → ℕ) := aeval (point x) p=0

omit [Fintype H] in
lemma prune (S : Finset (H → ℕ)) {n : ℕ}
    (h : ∀ T ⊆ S,n^K ≤ T.card^(K+1) → ¬ Sparse (fun t : ↥T => t.val) d L) :
    ∃ R V, SigmaPeel.Covers
      (fun p : MvPolynomial H ℚ => p≠0 ∧ p∈restrictDegree H ℚ d)
      vanishes S R V ∧
      V.card ≤ (L+1)*(Nat.log 2 S.card+1) ∧ ¬n^K≤R.card^(K+1) := by
  apply SigmaPeel.cover (big:=fun T => n^K ≤ T.card^(K+1)) (Nat.succ_pos L)
  intro T s w
  have e := h T s w
  unfold SigmaPaint.Sparse at e
  push Not at e
  obtain ⟨p,t,v,b⟩ := e
  rw [Fintype.card_coe] at b
  refine ⟨p,⟨v,t⟩,b.trans_le (Nat.mul_le_mul (Nat.le_succ _) ?_)⟩
  apply le_trans _ (SigmaSaving.filter_restrict T (vanishes p))
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩

#print axioms points_size
#print axioms points_hit
#print axioms prune
end
end SigmaTables
