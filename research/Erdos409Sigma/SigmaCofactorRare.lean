import SigmaCofactorCover

/-! Four sufficiently small cofactors exclude broad families of initial pairs. -/

namespace SigmaCofactor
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
open SigmaGenericPair (pair atPoint column evaluate)
open SigmaLookup (Short Small)
open SigmaLong (eqn eqn_bi)
open SigmaAtlas (Bidegree)
open SigmaRigidPaths (OnAny)
open Polynomial
variable {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {c : ℕ → J} {h k m n : ℕ}
open SigmaTables (Broad atIndex input)
open SigmaSieve (Chain)
open SigmaOrbit (boundedHeight)
variable {A Q : ℕ → ℕ → ℕ} {j : ℕ}

set_option exponentiation.threshold 1024 in
theorem impossible (s : ∀ᶠ i in u,Chain (N i) 5 (A i) (Q i))
    (a : Broad u N (start Q A 0))
    (b : ∀ j≤3,boundedHeight l (rate N) (variableAt u (atIndex A j))) : False := by
  obtain ⟨n,D,w,e,p⟩ := triple_list (k:=384) (marks s a b _)
  obtain ⟨B,t⟩ := eventually_atTop.1 ((marked_cover n).and w)
  choose! E z r using fun m (hm : B ≤ m) => (t m hm).1 (D m) (t m hm).2 (e m)
  have y : ∀ᶠ m in atTop,(E m).card^96 ≤ m^95 := eventually_atTop.2 ⟨B,z⟩
  have v : ∀ᶠ i in u,∀ j : Fin 4,start Q A j i∉E (N i) :=
    eventually_all.mpr fun j => forward s a _ (by omega) 95 _ y
  have h : ∀ᶠ i in u,∀ j : Fin 4,A i j^2 ≤ N i^3 := by
    refine eventually_all.mpr fun j => SigmaTables.room ?_ (b j (by omega))
    filter_upwards [s] with i si
    exact (si.1 j (by omega)).1.pos
  obtain ⟨i,si,pi,vi,hi,bi⟩ := (s.and (p.and (v.and (h.and
    (l.eventually (eventually_ge_atTop (max B 1))))))).exists
  obtain ⟨j,d,u⟩ := r (N i) (le_of_max_le_left bi) (A i) (Q i) si (by
    intro j hj
    have x : A i j^2 ≤ N i^3 := hi ⟨j,by omega⟩
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [←pow_mul,mul_comm 3 2,pow_mul,←pow_mul (N i)]
    exact (Nat.pow_le_pow_left x _).trans (by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (le_of_max_le_right bi) (by decide : 3*3≤5*2))) pi
  exact vi ⟨j,by omega⟩ u

#print axioms impossible
end
end SigmaCofactor
