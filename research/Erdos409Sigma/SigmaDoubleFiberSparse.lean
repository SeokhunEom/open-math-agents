import SigmaDoubleFiberAvoid

/-! Pruning inside label fibers still gives sparse sets with the required exponent. -/

namespace SigmaDouble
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
open MvPolynomial SigmaPaint SigmaTables
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ} {c : ℕ → J}
variable {f : ℕ → H → ℕ} {V : ℕ → J → Finset (MvPolynomial H ℚ)}

lemma sparse_fiber (g : AlgebraicIndependent (lookup l plain) (coords u f))
    (a : Broad u N f) (s : Small u N plain c) (b : ∀ᶠ i in u,∀ j,f i j<N i^m)
    {X : Set ℕ} (w : X∈u) (K d L B : ℕ) :
    ∃ n ≥ B,∃ j,∃ T ⊆ points f N {i | i∈X ∧ c i=j} m n,
      n^K ≤ T.card^(K+1) ∧ Sparse (fun t : ↥T => t.val) d L := by
  by_contra! h
  choose! R V e r t using fun n j (p : B≤n) =>
    prune (points f N {i | i∈X ∧ c i=j} m n) (n:=n) (h n p j)
  have z : ∀ᶠ n : ℕ in atTop,∀ j,(V n j).card ≤
      (L+1)*(Nat.log 2 (n^(m*Fintype.card H+1))+1) := by
    filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop B] with n hn hB
    intro j
    refine (r n j hB).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right ?_)))
    exact (points_size _ _ _).trans (Nat.pow_le_pow_right hn (Nat.le_succ _))
  have y := fiber_avoid (d:=d) g s z ((eventually_ge_atTop B).mono fun n h j => (e n j h).valid)
  have x := broad_fiber (k:=K) a s R
    ((eventually_ge_atTop B).mono fun n h j => (lt_of_not_ge (t n j h)).le)
  obtain ⟨i,hi,hb,hx,hy,hB⟩ :=
    ((show ∀ᶠ i in u, i∈X from Ultrafilter.mem_coe.mpr w).and (b.and (x.and (y.and (l.eventually (eventually_ge_atTop B)))))).exists
  have u : f i ∈ points f N {t | t∈X ∧ c t=c i} m (N i) :=
    mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => mem_range.mpr (hb j),i,⟨hi,rfl⟩,rfl,rfl⟩
  obtain ⟨p,k,v⟩ := ((e _ _ hB).cover _ u).resolve_left hx
  exact hy p k v

#print axioms sparse_fiber
end
end SigmaDouble
