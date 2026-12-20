import SigmaQuotaZero
import SigmaDoubleCutoff

/-! Restrict a nonnegative local bound to the finite places dividing a chosen modulus. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)
variable {J I A : Type} {a q r M n k K d w : ℕ} {v : Place ℚ}
variable {p b : Place ℚ → ℝ} {ε C B : ℝ}

def hit (M : ℕ) : Place ℚ → Prop
  | .inf _ => False
  | .fin u => u.abv (M:ℚ)≠1

def trim (b : Place ℚ → ℝ) (M : ℕ) (v : Place ℚ) :=
  if hit M v then b v else 0

def cut (b : Place ℚ → ℝ) (M : ℕ) := mean (trim b M)

lemma trim_mean (l : Light b) (M : ℕ) : HasMean (trim b M) (cut b M) := by
  apply Light.hasMean
  apply l.mono
  intro v
  unfold trim
  split
  · exact le_rfl
  simp

lemma cut_le (l : HasMean b B) (e : ∀ v,0≤ b v) (M : ℕ) : cut b M≤ B := by
  apply (trim_mean l.light M).le l
  intro v
  unfold trim
  split
  · exact le_rfl
  exact e _

lemma add_cut (l : Light b) (m : 0< M) (t : 0< n)
    (g : M.Coprime n) : cut b M+cut b n≤ cut b (M*n) := by
  apply ((trim_mean l M).add (trim_mean l n)).le (trim_mean l _)
  intro v
  cases v with
  | inf v => simp [trim,hit]
  | fin v =>
    by_cases a : v.abv (M:ℚ)=1
    · by_cases z : v.abv (n:ℚ)=1 <;> simp [trim,hit,a,z,map_mul]
    have j := SigmaTripleCharts.units v m t a g
    simp [trim,hit,a,j,map_mul]

#print axioms trim_mean
#print axioms cut_le
#print axioms add_cut
end
end SigmaDune
