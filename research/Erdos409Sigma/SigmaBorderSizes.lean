import SigmaBorderDenominators

/-! A full denominator implies that the two consecutive square primes sit at the lower exponent. -/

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

lemma Window.critical (v : Window a q r b P Q)
    (s : ok l a q x) (t : ok l a q y)
    (f : Full u N (jac P Q (variableAt u r) x y)) :
    Budget u N 1 q ∧ Budget u N 1 r := by
  have h := (v.den s t).resolve_right (big f)
  have e (δ : ℝ) (k : 1<δ) : ∀ᶠ i in u,log (q i)≤δ*rate N i ∧ log (r i)≤δ*rate N i := by
    have z := f.lower (show 1-(δ-1)/2<1 by linarith only [k])
    filter_upwards [h ((δ-1)/2) (by linarith only [k]),z,v.lower] with i a b c
    change rate q i≤δ*rate N i ∧ rate r i≤δ*rate N i
    constructor <;> linarith only [a,b,c.1,c.2.1]
  exact ⟨fun d h => (e _ h).mono fun _ g => g.1,fun d h => (e _ h).mono fun _ g => g.2⟩

lemma Window.factors (v : Window a q r b P Q) :
    Budget u N 2 a ∧ Budget u N 2 b := by
  have e (δ : ℝ) (k : 2<δ) : ∀ᶠ i in u,log (a i)≤δ*rate N i ∧ log (b i)≤δ*rate N i := by
    filter_upwards [v.cap _ (sub_pos.mpr k),v.lower] with i h c
    change rate a i≤δ*rate N i ∧ rate b i≤δ*rate N i
    constructor <;> linarith only [h,c.1,c.2.1,c.2.2]
  exact ⟨fun d h => (e _ h).mono fun _ g => g.1,fun d h => (e _ h).mono fun _ g => g.2⟩

#print axioms Window.critical
#print axioms Window.factors
end
end SigmaBorder
