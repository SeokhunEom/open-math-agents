import SigmaStackDenominators

/-! Products with two unlisted primes control both sides of the transported ratio. -/

namespace SigmaStack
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
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
open SigmaGenericPair (pair)
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaThreeMin (Step)
open SigmaBorder (High Scale Order)
open SigmaShortRank (pool)
variable {I J : Type} {d k m n : ℕ} {f g h : ℕ → U u} {r : ℕ → ℕ → ℚ}
variable {a q b c z w : ℕ → ℕ → ℕ}
variable {x y t : U u} {W : Submodule (constants l) (U u)}
variable {B K A Q : ℕ → ℕ}

lemma unlisted {w : Bool → U u} (e : AlgebraicIndependent (Tables l) w)
    (i : Bool) (r : w i=variableAt u A) : ¬Small u N plain A := by
  intro d
  have m : variableAt u A∈Tables l := read_mk.mpr (d.map fun n => (n:ℚ))
  apply e.transcendental i
  rw [r]
  exact isAlgebraic_algebraMap (⟨_,m⟩ : Tables l)

lemma remove (p : ∀ᶠ i in u,(Q i).Prime) (d : ¬Small u N plain Q)
    (h : t∈constants l) (e : t*variableAt u Q∈regular l) : t∈regular l := by
  have a : t*variableAt u Q/variableAt u Q=t :=
    mul_div_cancel_right₀ t (SigmaPlace.prime_nz p)
  have s : t∈SigmaPlace.place u Q := SigmaPlace.table_mem (l:=l) p d (SigmaTables.fixed h)
  exact a ▸ SigmaBorder.divide_reg p e (by rwa [a])

lemma unit_ratio (e : AlgebraicIndependent (Tables l) (pair u A Q))
    (a : ∀ᶠ i in u,(A i).Prime) (q : ∀ᶠ i in u,(Q i).Prime)
    (s : variableAt u Q∈small (rate_top l)) (m : t∈Tables l) (n : t≠0)
    (h : t*variableAt u Q∈regular l ∧ t*variableAt u Q∈small (rate_top l))
    (j : variableAt u A/t^2∈regular l) : t∈Base l := by
  have w : t∈constants l := SigmaTables.mem_constants.mpr ⟨by
    simpa only [mul_div_cancel_right₀ _ (SigmaPlace.prime_nz q)] using div_mem h.2 s,m⟩
  have r := remove q (unlisted e false rfl) w h.1
  have b : (t^2)⁻¹∈regular l := remove a (unlisted e true rfl) (inv_mem (pow_mem w 2))
    (by rwa [mul_comm,←div_eq_mul_inv])
  apply SigmaLocal.small_unit r
  convert mul_mem r b using 1
  field_simp

#print axioms unlisted
#print axioms remove
#print axioms unit_ratio
end
end SigmaStack
