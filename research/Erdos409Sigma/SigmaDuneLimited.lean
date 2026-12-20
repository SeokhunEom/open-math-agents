import SigmaDuneEnvelope

/-! A finite family of logarithmic derivatives of polynomial height has bounded total loss. -/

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
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {h : ℕ → Place ℚ → ℝ}
open SigmaRank (ld)
open SigmaIncline (Admits)
variable {f g : J → ℚ} {F : Type} [Field F]
open SigmaGenericPair (variableAt)
variable {T Q : ℕ → ℕ} {Y Z : J → U u}

def env [Fintype J] (Q : ℕ → ℕ) (Z : J → U u) (i : ℕ) :=
  ceiling (Q i) (fun j => (Z j).rep i)

lemma limited [Fintype J] (l : Tendsto N u atTop) (y : ∀ᶠ i in u,0< Q i)
    (a : variableAt u Q∈small (rate_top l)) (t : ∀ j,Z j∈small (rate_top l)) :
    Limited u N (env Q Z) := by
  refine ⟨y.mono (fun i p => (ceiling_mean p (fun j => (Z j).rep i)).light),
    .of_forall (fun _ v => ceiling_nn _ _ v),?_⟩
  obtain ⟨k,g⟩ := mk_mem_bddHeight.mp a
  choose C w using fun j => mem_bddHeight.mp (t j)
  refine ⟨2*(k:ℝ)+∑ j,(C j:ℝ),?_⟩
  filter_upwards [g,eventually_all.mpr w,y] with i v m o
  have s := SigmaUltralog.cost_pow (Nat.cast_ne_zero.mpr o.ne') 1
  rw [pow_one] at s
  rw [env,(ceiling_mean o _).eq,add_mul,mul_assoc,sum_mul]
  exact add_le_add (s.trans (mul_le_mul_of_nonneg_left v (by norm_num)))
    (sum_le_sum fun i _ => m i)

#print axioms limited
end
end SigmaDune
