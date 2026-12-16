import SigmaDoubleJoint

/-! Nonoverlapping windows of prime factors give two coprime choices close enough to the level. -/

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

structure Band (n k K M : ℕ) : Prop where
  pos : 1 < M
  upper : M ≤ n
  lower : n^k ≤ M^(k+1)
  factors : ∀ p : ℕ,p.Prime → p ∣ M → n ≤ p^(K+2) ∧ p^k ≤ n

lemma Band.disjoint {j : ℕ} (h : Band n k K M) (g : Band n m j T) (p : K+2 < m) :
    M.Coprime T := by
  apply Nat.coprime_of_dvd
  intro v hv vm vt
  have w := Nat.pow_lt_pow_right hv.one_lt p
  exact (not_le.mpr w) (((g.factors _ hv vt).2).trans ((h.factors _ hv vm).1))

lemma Band.close (h : Band n k K M) (e : 1≤(k:ℝ)*ε) :
    log n ≤ log M+ε*log n := by
  have a : 0<M := Nat.zero_lt_of_lt h.pos
  have b := SigmaUltralog.log_le_nat (pow_pos (a.trans_le h.upper) k) h.lower
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at b
  push_cast at b
  have p : 0≤log M := Real.log_nonneg (by exact_mod_cast a)
  have t := SigmaUltralog.log_le_nat a h.upper
  have k₀ : 0 < (k:ℝ) := by
    by_contra! u
    have : (k:ℝ)=0 := le_antisymm u (by positivity)
    rw [this,zero_mul] at e
    norm_num at e
  apply le_of_mul_le_mul_left _ k₀
  linarith only [b,t,mul_le_mul_of_nonneg_right e (p.trans t)]

lemma debit (h : a*q^2 ≤ b*r^2) (pa : 0<a) (pq : 0<q) (pb : 0<b) (pr : 0<r)
    (u : log a≤C+ε) (v : log b≤C+ε) (w : C≤log M+ε) (e : 0≤ε) :
    loss M a q r ≤ 2*ε := by
  have t := SigmaUltralog.log_le_nat (Nat.mul_pos pa (pow_pos pq 2)) h
  push_cast at t
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at t
  push_cast at t
  exact max_le (by positivity) (by linarith)

#print axioms Band.disjoint
#print axioms Band.close
#print axioms debit
end
end SigmaDouble
