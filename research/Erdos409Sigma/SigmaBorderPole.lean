import SigmaBorderRegular

/-! A single pole forces the corresponding large prime to clear any jointly bounded denominator. -/

namespace SigmaBorder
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
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}
open SigmaPlace (place mem_place prime_nz clear_mk)
open SigmaSharp (belongs)
open SigmaTables (Partial)
open Polynomial
variable {P Q : Partial l} {s : U u} {F : IntermediateField (constants l) (U u)}
open SigmaPlace (tangent fall_table no_inverse fall_mem)
open SigmaTables (bounded)
open SigmaTables (jac)
open SigmaSharp (source_mem zero_partials coordinates den_le_height log_abs num_nonneg price)
open SigmaGenericPair (pair)
open SigmaLocalization (fractions)
open ArithmeticJacobian SigmaSum
open SigmaExcess (split_height den_eq)
variable {δ η : ℝ} {P₁ Q₁ : Partial l}
open SigmaSharp (factor area derivatives output components cancel divide_num)
open SigmaThreeMin (Step)
variable {M T : ℕ → ℕ}
variable {G : IntermediateField (constants l) (U u)}
open SigmaBand (margin)
variable {X Y D H : U u}
open SigmaPackBox (Low Fit width controlled)
open SigmaJoint (rel scalar)
open SigmaCombine (Budget both debt)
open SigmaCorrespondence (phi)
variable {B K : ℕ → ℕ} {k : ℕ} {ε : ℝ}
open SigmaCombine (triple ok)
open SigmaOrbit (boundedHeight)
variable {α β γ : ℝ} {f g h : U u}

lemma pole_dvd (p : ∀ᶠ i in u,(r i).Prime) (e : x∉place u r) :
    ∀ᶠ i in u,r i∣debt x i := by
  filter_upwards [p,Ultrafilter.eventually_not.mpr (mem_place.not.mp e)] with i a b
  rwa [a.coprime_iff_not_dvd,not_not] at b

lemma divide_prime (l : Tendsto N u atTop) (h : ∀ᶠ i in u,r i∣B i) :
    variableAt u B/variableAt u r∈regular l := by
  let d i := B i/r i
  have z : variableAt u B/variableAt u r = variableAt u d := by
    simp only [variableAt,liftQ,div_eq_mul_inv,←mk_inv,←map_mul]
    apply mk_eq_mk.mpr
    filter_upwards [h] with i t
    simp only [Pi.mul_apply,Pi.inv_apply,d,←div_eq_mul_inv]
    exact (Nat.cast_div_charZero t).symm
  rw [z]
  exact nat_mem l _

lemma pay (l : Tendsto N u atTop) (p : ∀ᶠ i in u,(r i).Prime) (h : ∀ᶠ i in u,N i≤r i)
    (v : x∉place u r) (g : Budget u N 1 B) (d : ∀ᶠ i in u,debt x i∣B i)
    (e : ∀ᶠ i in u,debt y i∣B i) (b : ∀ᶠ i in u,0<B i) :
    variableAt u r*y∈regular l := by
  have k := high_nat h (l.eventually (eventually_gt_atTop 0))
  apply absorb_clear g b k _ e
  apply divide_prime
  filter_upwards [pole_dvd p v,d] with i s t using s.trans t

lemma divide_reg (p : ∀ᶠ i in u,(r i).Prime) (h : x∈regular l)
    (v : x/variableAt u r∈place u r) : x/variableAt u r∈regular l := by
  by_cases z : x=0
  · simp [z]
  apply fall_reg p _ h
  intro w
  apply no_inverse p
  convert mul_mem w v using 1
  field_simp

#print axioms pole_dvd
#print axioms divide_prime
#print axioms pay
#print axioms divide_reg
end
end SigmaBorder
