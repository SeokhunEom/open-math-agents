import SigmaInclineBudget

/-! The small menu for one dependent pair, omitting identically zero derivatives. -/

namespace SigmaIncline
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaVolumeModel
open SigmaTri (cl prior)
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {a q r : ℕ} {s : ℚ}

inductive Mode where
  | base
  | right
  | top
deriving DecidableEq, Inhabited

instance : Fintype Mode :=
  ⟨{.base,.right,.top},by intro i;cases i <;> simp⟩

def raw {K : Type} (q r a : K) : Mode → K
  | .base => q
  | .right => r
  | .top => a

def rateAt {K : Type} [Field K] (s : K) : Mode → K
  | .base => 1
  | .right => s
  | .top => -2*(1+s)

def point {K : Type} [Field K] (q r a s : K) (i : Mode) :=
  if rateAt s i=0 then q else raw q r a i

def ratio {K : Type} [Field K] (s : K) (i : Mode) :=
  if rateAt s i=0 then 1 else rateAt s i

section
variable {K : Type} [Field K] {q r a s : K}

lemma choose (i : Mode) :
    (point q r a s i=q ∧ ratio s i=1) ∨
    (point q r a s i=raw q r a i ∧ ratio s i=rateAt s i) := by
  unfold point ratio
  split <;> simp

lemma pnz (h : q≠0) (k : r≠0) (e : a≠0) (i : Mode) : point q r a s i≠0 := by
  unfold point
  split
  · exact h
  cases i <;> assumption

lemma rnz (s : K) (i : Mode) : ratio s i≠0 := by
  unfold ratio
  split
  · exact one_ne_zero
  assumption
end

lemma local_price (g : Split q r a) (s : ℚ) (v : Place ℚ) :
    ∃ i : Mode,earn s v+fee (point (q:ℚ) r a s i) v≤ log (v.abv (ratio s i)) := by
  have e : ∃ i,Bid s v (raw (q:ℚ) r a i) (rateAt s i) := by
    rcases cover g s v with h|h|h
    · exact ⟨.base,h⟩
    · exact ⟨.right,h⟩
    exact ⟨.top,h⟩
  obtain ⟨i,_,t,w⟩ := e
  refine ⟨i,?_⟩
  simpa only [point,ratio,ite_eq_right t] using w

#print axioms pnz
#print axioms rnz
#print axioms local_price
end
end SigmaIncline
