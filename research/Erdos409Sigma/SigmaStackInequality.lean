import SigmaStackRestrict

/-! The upper bound on the first output forces the second to be of nearly full size. -/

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

lemma forced {D M a q : ℕ} {z w : ℚ}
    (p : 0<D) (h : D*n^2 ≤ 4*(a*q^2)) (b : 4≤n)
    (g : |z| ≤ ((M^2*D:ℕ):ℚ)) (e : (a:ℚ)*q^2 ≤ 2*(|z| * |w|^2+1)) :
    (n:ℚ) ≤ 4*M*|w| := by
  have d : (D:ℚ)*n^2 ≤ 4*((a:ℚ)*q^2) := by exact_mod_cast h
  have v := mul_le_mul_of_nonneg_right g (sq_nonneg |w|)
  push_cast at v
  have r : (16:ℚ) ≤ D*n^2 := by
    exact_mod_cast (show 16≤D*n^2 from (Nat.pow_le_pow_left b 2).trans
      (Nat.le_mul_of_pos_left _ p))
  have s : (D:ℚ)*n^2 ≤ D*(4*M*|w|)^2 := by linarith only [e,d,v,r]
  exact le_of_sq_le_sq (le_of_mul_le_mul_left s (by exact_mod_cast p)) (by positivity)

#print axioms forced
end
end SigmaStack
