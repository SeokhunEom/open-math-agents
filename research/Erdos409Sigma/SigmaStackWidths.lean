import SigmaStackPair
import SigmaStackRestrict

/-! Increasing root indices give a negligible common denominator on the combined sample. -/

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

def scale (N : ℕ → ℕ) := gather fun j => width (j+1) N

variable (p : Stack u v)
include p

lemma Stack.thin (l : Tendsto N u atTop) : Tiny v (rate (size N)) (rate (scale N)) := by
  intro ε e
  obtain ⟨m,w⟩ := exists_nat_gt (1/ε)
  apply p
  filter_upwards [eventually_ge_atTop m] with j h
  have s : 1≤ ((j+1:ℕ):ℝ)*ε := by
    apply (div_le_iff₀ e).mp
    exact w.le.trans (by exact_mod_cast Nat.le_succ_of_le h)
  filter_upwards [(SigmaPackBox.wide l (Nat.succ_ne_zero j)).eventually
    (eventually_gt_atTop 0)] with i b
  simp only [rate,size,scale,gather_pair]
  have d : (width (j+1) N i)^ (j+1) ≤ N i := Nat.pow_nthRoot_le (.inl (Nat.succ_ne_zero j))
  have f : 0 < (width (j+1) N i:ℝ) := by exact_mod_cast b
  have g := Real.log_le_log (pow_pos f (j+1)) (show (width (j+1) N i:ℝ)^(j+1) ≤ N i by
    exact_mod_cast d)
  rw [Real.log_pow] at g
  have a := mul_le_mul_of_nonneg_left g e.le
  have c := mul_le_mul_of_nonneg_right s (Real.log_natCast_nonneg (width (j+1) N i))
  linarith only [a,c]

lemma Stack.fit (m : ∀ j,Fit u B (width (j+1) N) (f j)) :
    Fit v (size B) (scale N) (p.hom f) := by
  apply p.test (fun n => controlled (size B n) (scale N n))
  exact .of_forall fun j => by simpa only [Fit,size,scale,gather_pair] using m j

#print axioms Stack.thin
#print axioms Stack.fit
end
end SigmaStack
