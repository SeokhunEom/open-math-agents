import SigmaBorderScale

/-! An input at the fourth-power boundary and a base algebraic over the input pair. -/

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

structure Window {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
    (a q r b : ℕ → ℕ) (P Q : Partial l) : Prop where
  step : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i)
  many : Broad u N (SigmaTables.input a q)
  free : AlgebraicIndependent (lookup l plain) (pair u a q)
  basis : SigmaTables.axes P Q (pair u a q)
  cap : Tiny u (rate N) (fun i => rate b i + 2*rate r i - 4*rate N i)
  next : variableAt u r ∈ belongs l a q

variable (v : Window a q r b P Q)
include v

lemma Window.prime : ∀ᶠ i in u,(r i).Prime := v.step.mono fun _ h => h.dst.qp

lemma Window.output : variableAt u b∈belongs l a q :=
  SigmaSharp.out_mem v.step (source_mem l a q true) (source_mem l a q false) v.next

lemma Window.lower : ∀ᶠ i in u,rate N i≤rate q i ∧ rate N i≤rate r i
    ∧ rate a i+2*rate q i≤rate b i+2*rate r i := by
  filter_upwards [v.step] with i t
  have m := log_le_nat (show 0<a i*q i^2 from mul_pos t.src.ap.pos
    (pow_pos t.src.qp.pos _)) (show a i*q i^2 ≤ b i*r i^2 by
      have g := t.eq
      unfold SigmaThreeMin.phi at g
      nlinarith only [g])
  have a₁ := t.src.ap.pos
  have q₁ := t.src.qp.pos
  have b₁ := t.dst.ap.pos
  have r₁ := t.dst.qp.pos
  push_cast at m
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow] at m
  exact ⟨log_le_nat t.src.scale t.src.lq.le, log_le_nat t.src.scale t.dst.lq.le,
    by simpa only [Nat.cast_ofNat,rate] using m⟩

#print axioms Window.prime
#print axioms Window.output
#print axioms Window.lower
end
end SigmaBorder
