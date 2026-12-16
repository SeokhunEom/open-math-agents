import SigmaDoubleBound

/-! An arbitrary fixed number of profitable copies cannot have a bounded common cost. -/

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
open SigmaUltralog (Z)
open SigmaSaving (rat)
variable {u : Ultrafilter ℕ} {F A I J : Type} [Field F] [Fintype A] [Fintype I]
variable {M N : ℕ → ℕ} {a q w b r : ℕ → I → ℕ} {s : ℕ → A → ℕ}
variable {x y z : ℕ → I → ℚ} {H : ℕ → ℝ} {l : Tendsto N u atTop}

omit [Fintype I] in
lemma expenses (m : ∀ j,Z u s j ∈ small (rate_top l)) (p : ∀ᶠ n in u,∀ j,0<s n j) :
    ∃ B : ℝ,∀ᶠ n in u,expense (s n) ≤ B*rate N n := by
  choose C h using fun j => mk_mem_bddHeight.mp (m j)
  refine ⟨∑ j,(C j:ℝ),?_⟩
  filter_upwards [eventually_all.mpr h,p] with n hn pn
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [←log_nat (pn j).ne']
  exact hn j

lemma too_much {ε B : ℝ}
    (t : Tendsto H u atTop) (j : B+1 ≤ Fintype.card I * ε)
    (p : ∀ᶠ n in u,expense (s n) ≤ B*H n)
    (h : ∀ᶠ n in u,∀ i,ε*H n ≤ reward (M n) (a n i) (q n i) (r n i) (x n i) (y n i) (z n i))
    (c : ∀ᶠ n in u,net M s a q r x y z n ≤ charge ℚ ℚ + 1/2*H n) : False := by
  obtain ⟨n,e,v,o,d,b⟩ := (p.and (h.and (c.and ((t.eventually (eventually_ge_atTop 0)).and
    (t.eventually (eventually_gt_atTop (2*charge ℚ ℚ))))))).exists
  have l := sum_le_sum (s:=univ) fun i _ => v i
  rw [sum_const,card_univ,nsmul_eq_mul] at l
  unfold net at o
  linarith only [mul_le_mul_of_nonneg_right j d,l,o,e,b]

#print axioms expenses
#print axioms too_much
end
end SigmaDouble
