import SigmaCertificatesAvoid

/-! Find a prime on the required scale satisfying all the finite conditions. -/

namespace SigmaCertificates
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
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaCell (Budget Framed Scale plus rem quot)
open SigmaLinear (residue reduce_pair Batch)
variable {b z d₀ : ℕ → ℕ}
open SigmaSharp (near)
variable {M : ℕ}
variable {R S : ℕ → ℕ → Prop}
set_option exponentiation.threshold 1100

lemma choose_prime (l : Tendsto N u atTop) (a q : ℕ → ℕ) (h : Constraint u N R) :
    ∃ p : ℕ → ℕ,Budget u N side (key p a q) ∧
      ∀ᶠ i in u,(p i).Prime ∧ floorP (N i)<p i ∧ R i (p i) := by
  obtain ⟨m,w⟩ := h
  let k := 4*m
  have pos (n : ℕ) : 0 < max 1 (floorP n) := by omega
  choose V v using fun n => SigmaLinear.batch (k+1) (pos n)
  have t : ∀ᶠ i in u,∃ p∈V (N i),(p:ℕ).Prime ∧ floorP (N i)<p ∧
      p≤2^(k+1)*floorP (N i) ∧ R i p := by
    filter_upwards [w,l.eventually floor_big] with i b d
    obtain ⟨m',y,e,z⟩ := b
    have g := v (N i)
    rw [max_eq_right d.1.le] at g
    have u : m' ≤ floorP (N i)^k := e.trans (by
      dsimp [k]
      rw [pow_mul]
      exact Nat.pow_le_pow_left d.2 _)
    obtain ⟨p,s,r⟩ := SigmaLinear.avoid g d.1 y u
    have j := g.2 p s
    exact ⟨p,s,j.1,j.2.1,j.2.2,z p r⟩
  obtain ⟨p,b⟩ := SigmaLabels.select t
  refine ⟨p,budget (V:=V) (M:=2^(k+1)) (k:=k+1) (fun n => (v n).1.le) ?_,?_⟩
  · exact b.mono fun _ w => ⟨w.1,w.2.1,w.2.2.2.1⟩
  exact b.mono fun _ w => ⟨w.2.1,w.2.2.1,w.2.2.2.2⟩

#print axioms choose_prime
end
end SigmaCertificates
