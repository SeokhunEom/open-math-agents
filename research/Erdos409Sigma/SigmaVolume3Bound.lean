import SigmaVolume3Limit
import SigmaVolume3Frame

/-! Bound total local profit by the shared height and an arbitrarily small error. -/

namespace SigmaVolume3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ} {a : ℕ → Fin 3 → ℕ}

open SigmaDouble (expense)
variable {A I B : Type} [Fintype A] [Fintype I] [Fintype B]
variable {s : ℕ → A → ℕ} {f : ℕ → I → B → Fin 3 → ℚ} {g : ℕ → I → B → ℚ}
variable {r : ℕ → I → ℝ} {H : ℕ → ℝ} {ε : ℝ}

theorem bound [Nonempty B]
    (h : ∀ᶠ n in v,∀ i,Profit (f n i) (g n i) (r n i))
    (m : ∀ᶠ n in v,∀ j,0<s n j)
    (l : Tendsto H v atTop) {x : I → Fin 3 → U v}
    (sm : ∀ j,vars (Z v s) x j∈small l) {d : Columns A I → Derivation ℚ (U v) (U v)}
    (w : Frame (Z v s) x (lifts v f) (ratios v g) d) (p : 0<ε) :
    ∀ᶠ n in v,(∑ i,r n i) - expense (s n) ≤ charge ℚ ℚ + ε*H n := by
  have a : ∀ i b j,lifts v f i b j≠0 := fun i b j =>
    mk_ne_zero.mpr (h.mono fun _ t => (t i).nx b j)
  have n (t) : ordinary d (join (Z v s) (lifts v f) t) ≠ 0 := by
    apply logged.mp
    rw [w.formula _ a]
    exact mul_ne_zero (inv_ne_zero (prod_ne_zero_iff.mpr (fun j _ =>
      mk_ne_zero.mpr (m.mono fun _ e => Nat.cast_ne_zero.mpr (e j).ne'))))
      (prod_ne_zero_iff.mpr fun i _ => mk_ne_zero.mpr (h.mono fun _ e => (e i).ny _))
  have k := w.coordinates.budget l sm w.member n
  simp only [w.formula _ a] at k
  exact transfer h m k p

lemma exceeds {C : ℝ}
    (t : Tendsto H v atTop) (j : C+1 ≤ Fintype.card I * ε)
    (p : ∀ᶠ n in v,expense (s n) ≤ C*H n)
    (h : ∀ᶠ n in v,∀ i,ε*H n ≤ r n i)
    (c : ∀ᶠ n in v,(∑ i,r n i) - expense (s n) ≤ charge ℚ ℚ + 1/2*H n) : False := by
  obtain ⟨n,e,y,o,d,b⟩ := (p.and (h.and (c.and ((t.eventually (eventually_ge_atTop 0)).and
    (t.eventually (eventually_gt_atTop (2*charge ℚ ℚ))))))).exists
  have z := sum_le_sum (s:=univ) fun i _ => y i
  rw [sum_const,card_univ,nsmul_eq_mul] at z
  linarith only [mul_le_mul_of_nonneg_right j d,z,o,e,b]

#print axioms bound
#print axioms exceeds
end
end SigmaVolume3
