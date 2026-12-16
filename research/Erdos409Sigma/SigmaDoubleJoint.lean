import SigmaDoubleBezout

/-! Two coprime affordable charts with small rewards control the unscaled determinant. -/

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

def loss (M a q r : ℕ) := max 0 (log a + log q - log M - log r)

def reward (M a q r : ℕ) (x y z : ℚ) :=
  SigmaVolumeTest.gain ![x,y] (M*z)-loss M a q r

lemma costs (h : reward M a q r x y z ≤ ε) (f : loss M a q r ≤ 2*ε)
    (u : den x≤ε) (v : den y≤ε) (i : height x≤C+ε) (j : height y≤B+ε) :
    den (M*z)≤7*ε ∧ height (M*z)≤C+B+7*ε := by
  have d := SigmaVolumeTest.control ![x,y] (M*z)
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at d
  unfold reward at h
  constructor
  · linarith only [d.1,h,f,u,v]
  linarith only [d.2,h,f,u,v,i,j]

lemma joint (p : 0<M) (n : z≠0) (d : M.Coprime T)
    (lm : loss M a q r ≤ 2*ε) (lt : loss T a q r ≤ 2*ε)
    (l : C≤log M+ε) (b : 0≤B) (s : 0≤ε)
    (u : den x≤ε) (v : den y≤ε) (i : height x≤C+ε) (j : height y≤B+ε)
    (h : reward M a q r x y z ≤ ε) (g : reward T a q r x y z ≤ ε) :
    den z≤22*ε ∧ height z≤B+22*ε := by
  obtain ⟨k,m⟩ := costs h lm u v i j
  obtain ⟨t,_⟩ := costs g lt u v i j
  have e : den z≤14*ε := by linarith only [coprime d z,k,t]
  have w : size z≤B+8*ε := max_le (by positivity) (by linarith only [stretch p n,m,l])
  rw [split_height z]
  constructor <;> linarith

#print axioms costs
#print axioms joint
end
end SigmaDouble
