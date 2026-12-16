import SigmaDoubleBand

/-! For a violating test, every second modulus coprime to one unsuccessful modulus is profitable. -/

namespace SigmaDouble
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
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)
open SigmaTables (Broad plain coords input atIndex record)
open SigmaOrbit (boundedHeight)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : ℚ} {a q b r M T k m n D K : ℕ} {ε C B : ℝ}

structure Bad (n a q b r : ℕ) (x y z : ℚ) (B ε : ℝ) : Prop where
  first : 0<a
  sq : 0<q
  last : 0<b
  out : 0<r
  rise : a*q^2 ≤ b*r^2
  pa : log a≤log n+ε
  pb : log b≤log n+ε
  dx : den x≤ε
  dy : den y≤ε
  hx : height x≤log n+ε
  hy : height y≤B+ε
  pos : 0≤ε
  wide : 0≤B
  fails : ¬ (den z≤22*ε ∧ height z≤B+22*ε)

lemma Bad.ne (v : Bad n a q b r x y z B ε) : z≠0 := by
  intro e
  apply v.fails
  have p := v.pos
  have l := v.wide
  rw [e,den_eq,SigmaDenominators.cost,height_log]
  simp only [Rat.den_zero,Rat.num_zero,Int.natAbs_zero,max_eq_right (Nat.zero_le 1),
    Nat.cast_one,Real.log_one]
  constructor <;> positivity

lemma Bad.gain (v : Bad n a q b r x y z B ε)
    (p : 0<M) (d : M.Coprime T) (h : log n≤log M+ε) (j : log n≤log T+ε)
    (g : reward M a q r x y z ≤ ε) :
    ε < reward T a q r x y z := by
  have w := fun (t : ℕ) (e : log n≤log t+ε) =>
    debit v.rise v.first v.sq v.last v.out v.pa v.pb e v.pos
  exact lt_of_not_ge fun t => v.fails
    (joint p v.ne d (w M h) (w T j) h v.wide v.pos v.dx v.dy v.hx v.hy g t)

#print axioms Bad.ne
#print axioms Bad.gain
end
end SigmaDouble
