import SigmaTablesPrune

/-! A full-size generic projection contains sparse subsets at arbitrarily large levels. -/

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

theorem sparse_set (g : AlgebraicIndependent (lookup l plain) (coords u f))
    (a : Broad u N f) (b : ∀ᶠ i in u,∀ j,f i j<N i^m)
    {X : Set ℕ} (w : X∈u) (K d L B : ℕ) :
    ∃ n ≥ B,∃ T ⊆ points f N X m n,
      n^K ≤ T.card^(K+1) ∧ Sparse (fun t : ↥T => t.val) d L := by
  by_contra! h
  choose! R V e r t using fun n (p : B≤n) => prune (points f N X m n) (n:=n) (h n p)
  have z : ∀ᶠ n : ℕ in atTop,(V n).card ≤
      (L+1)*(Nat.log 2 (n^(m*Fintype.card H+1))+1) := by
    filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop B] with n hn hB
    refine (r n hB).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right ?_)))
    exact (points_size X _ _).trans (Nat.pow_le_pow_right hn (Nat.le_succ _))
  have y := avoid (d:=d) g z ((eventually_ge_atTop B).mono fun n h => (e n h).valid)
  have x := a K R ((eventually_ge_atTop B).mono fun n h => (lt_of_not_ge (t n h)).le)
  obtain ⟨i,hi,hx,hy,hB⟩ := ((points_hit w b).and (x.and (y.and (l.eventually (eventually_ge_atTop B))))).exists
  obtain ⟨p,k,u⟩ := ((e _ hB).cover _ hi).resolve_left hx
  exact hy p k u

#print axioms sparse_set
end
end SigmaTables
