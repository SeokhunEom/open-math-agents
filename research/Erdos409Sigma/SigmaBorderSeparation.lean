import SigmaBorderLinearBounds

/-! Regular quotients give an Archimedean separation for unequal size exponents. -/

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

lemma High.divisor (s : High u N α y) (e : x/y∈regular l)
    (h : x≠0) (k : y≠0) : High u N α x := by
  have n := div_ne_zero h k
  have f := (high_of_regular e n).times s n k
  rwa [zero_add,div_mul_cancel₀ _ k] at f

lemma High.force (s : High u N α y) (e : x/y∈regular l)
    (w : Scale u N β x) (p : β<α) (k : y≠0) : x=0 := by
  by_contra h
  exact p.not_ge (tight l (s.divisor e h k) w)

lemma High.divides (v : Budget u N 1 B) (k : ∀ᶠ i in u,0<B i) (s : High u N 1 y)
    (e : variableAt u B/y∈regular l) : Scale u N 1 y := by
  have z : variableAt u B≠0 :=
    mk_ne_zero.mpr (k.mono fun _ h => Nat.cast_ne_zero.mpr h.ne')
  have a := scale_base (inv_mem (absorb v k s e))
  have m := (size_nat v).mul a (show (0:ℝ)≤1 by norm_num) (by norm_num)
  rwa [inv_div,mul_div_cancel₀ _ z] at m

lemma High.full (v : High u N 1 y) (e : variableAt u (debt x)/y∈regular l) :
    Full u N x := by
  intro b s g
  have n : variableAt u (debt x)≠0 :=
    mk_ne_zero.mpr (.of_forall fun i => Nat.cast_ne_zero.mpr (SigmaCombine.pos x i).ne')
  exact s.not_ge (tight l (v.divisor e n (v.nz l zero_lt_one)) (size_nat g))

#print axioms High.divisor
#print axioms High.force
#print axioms High.divides
#print axioms High.full
end
end SigmaBorder
