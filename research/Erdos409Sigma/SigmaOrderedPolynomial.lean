import SigmaOrderedDependence

/-! A single polynomial works on the product of sufficiently many observation sets, uniformly over levels and window locations. -/

namespace SigmaOrdered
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
open SigmaUltralog (Z N)
open SigmaRank (Run Tag Difference readAt)
open SigmaSaving (starts first initial input output atStep)
variable {I : Type} {D₀ h m : ℕ} {u : Ultrafilter ℕ} {M B : ℕ → ℕ} {q a : ℕ → I → ℕ → ℕ}
variable [Fintype I] [LinearOrder I] {W : Set (Index Unit I (SigmaSaving.Steps I m))}
open MvPolynomial

lemma annihilator {T : Type} {x : ℕ → T → ℚ}
    (h : ¬ AlgebraicIndependent ℚ (liftRows u x)) :
    ∃ P : MvPolynomial T ℚ, P ≠ 0 ∧ ∀ᶠ n in u,eval (x n) P = 0 := by
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨P,p,z⟩ := h
  let f : T → ℕ → ℚ := fun i n => x n i
  have e : aeval f P = fun n => eval (x n) P := by
    funext n
    let g := Pi.evalRingHom (fun _ : ℕ => ℚ) n
    rw [←aeval_eq_eval]
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval f g.toRatAlgHom) P
  refine ⟨P,z,mk_eq_zero.mp ?_⟩
  change liftQ u (fun n => eval (x n) P) = 0
  rw [←e]
  exact (DFunLike.congr_fun (MvPolynomial.comp_aeval f (liftQ u).toRatAlgHom) P).trans p

theorem polynomial (D₀ m : ℕ) (p : 0 < h) :
    ∃ P : MvPolynomial (Fin (7*h) × Fin (D₀+1)) ℚ, P ≠ 0 ∧ ∃ T : ℕ, ∀ M > T, ∀ B x,
      (∀ i,(fun j => x (i,j)) ∈ readings D₀ m h M B) → eval x P = 0 := by
  obtain ⟨f,hf⟩ := exists_surjective_nat (MvPolynomial (Fin (7*h) × Fin (D₀+1)) ℚ)
  let good (i : ℕ) := (range (i+1)).filter (fun j => f j ≠ 0)
  let F (i : ℕ) := ∏ j ∈ good i, f j
  have np (i : ℕ) : F i ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ hj => (mem_filter.mp hj).2
  by_contra! fail
  choose M big B x g missed using fun i : ℕ => fail (F i) (np i) i
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have tm : Tendsto M u atTop := tendsto_atTop_mono (fun i => (big i).le) tl
  have : Nonempty (Fin (7*h)) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨P,n,e⟩ := annihilator (dependence p (by rw [Fintype.card_fin]) tm x g)
  obtain ⟨j,rfl⟩ := hf P
  obtain ⟨i,w,l⟩ := (e.and (tl.eventually (eventually_ge_atTop j))).exists
  have goodj : j ∈ good i := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),n⟩
  apply missed i
  unfold F
  rw [map_prod]
  exact Finset.prod_eq_zero goodj w

#print axioms annihilator
#print axioms polynomial
end
end SigmaOrdered
