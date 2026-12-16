import SigmaRunEquation

/-! Over the field of negligible height both primes are transcendental. Specializing a nonzero row or column at either prime therefore stays nonzero. -/

namespace SigmaLong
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
open SigmaShift (Free)
open SigmaGenericPair (atPoint pair column)
open SigmaMoving (series col series_coeff series_deg series_at series_map monoValue)
open SigmaAtlas (Bidegree ZeroAt)
open SigmaFibres (rowQ rowA Proper)
open Polynomial
variable {n m h d k j i : ℕ}
variable {u : Ultrafilter ℕ} {q a N : ℕ → ℕ} {l : Tendsto N u atTop}

lemma free_coord (l : Tendsto N u atTop) (h : ∀ᶠ i in u,N i≤q i) :
    Transcendental (Base l) (variableAt u q) := by
  intro a
  obtain ⟨p,b⟩ := base_closed a
  have s : (variableAt u q)⁻¹∈regular l := by
    rw [←b,←map_inv₀]
    exact (regular l).algebraMap_mem _
  exact (large l h).2 s

lemma single (l : Tendsto N u atTop) (h : ∀ᶠ i in u,N i≤q i)
    (v : Fin n → Base l) (t : Fin n) (e : v t≠0) :
    ∀ᶠ i in u,rowSum (fun j => (v j : U u).rep i) (q i) ≠ 0 := by
  have b : series v≠0 := by
    intro g
    apply e
    rw [←series_coeff v t,g,coeff_zero]
  have z : aeval (variableAt u q) (series v)≠0 := fun g =>
    b (transcendental_iff_injective.mp (free_coord l h) (g.trans (map_zero _).symm))
  apply mk_ne_zero.mp
  show liftQ u (fun i => rowSum (fun j => (v j : U u).rep i) (q i)) ≠ 0
  convert z using 2
  simp only [series,map_sum,map_mul,map_pow,aeval_C,aeval_X]
  unfold rowSum
  have r (j : Fin n) : algebraMap (Base l) (U u) (v j)*variableAt u q^j.val =
      liftQ u (fun i => (v j : U u).rep i*(q i:ℚ)^j.val) := by
    change _=liftQ u ((v j : U u).rep * (fun i => (q i:ℚ))^j.val)
    rw [map_mul,map_pow,show liftQ u (v j : U u).rep=(v j : U u) from mk_rep _]
    rfl
  simp_rw [r]
  rw [←map_sum]
  congr 1
  ext i
  rw [Finset.sum_apply]

lemma eval (v : Fin n × Fin n → Base l) (q a : ℕ → ℕ) :
    ∑ t,v t • column u q a t =
    liftQ u (fun i => atPoint (fun t => (v t : U u).rep i) (q i,a i)) := by
  have aux (t) : v t • column u q a t =
      liftQ u ((fun i => (monoValue (q i,a i) t:ℚ)) * (v t : U u).rep) := by
    rw [map_mul,←SigmaGenericPair.column_lift,show liftQ u (v t : U u).rep=(v t : U u) from mk_rep _,mul_comm]
    rfl
  simp_rw [aux]
  rw [←map_sum]
  apply congrArg
  funext i
  rw [Finset.sum_apply]
  rfl

#print axioms free_coord
#print axioms single
#print axioms eval
end
end SigmaLong
