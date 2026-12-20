import SigmaJac3Size
import SigmaJac3Residue
import SigmaJac3Orders

/-! Bound the cofactors from above along the two transitions. -/

namespace SigmaJac3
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
open SigmaVolume3 (field cube Good Dual Works Rule plot dets)
open SigmaThreeMin (Step)
open SigmaLocal3 (Valid Mode input stage slope price gross score)
open SigmaCorrespondence (phi)
open SigmaBorder (High Scale Order)
open SigmaPlace (prime_nz)
open SigmaExcess (den_eq)
variable {a q r b z c t : ℕ → ℕ} {D : Fin 3 → Partial l} {X : Fin 3 → U u}
variable {x y w Y : U u} {k K : ℕ} {ε α β γ : ℝ}


lemma next_small (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (p : Scale u N 2 (variableAt u a))
    (y : Scale u N 1 (variableAt u q)) : Scale u N 2 (variableAt u b) := by
  have i : Scale u N 0 1 := SigmaBorder.scale_base (l:=l) (one_mem _)
  have m := SigmaBorder.high_nat (s.mono fun _ e => e.dst.lq.le)
    (l.eventually (eventually_gt_atTop 0))
  have n := prime_nz (s.mono fun _ e => e.dst.qp)
  have k := m.times m n n
  have x : Scale u N 4 (variableAt u b*(variableAt u r*variableAt u r)) := by
    rw [←sq,eq_sub_of_add_eq (SigmaBracketBound.step s)]
    exact ((p.add l (by norm_num) (i.up (by norm_num))).mul (y.phi l)
      (by norm_num) (by norm_num)).sub l (by norm_num) (i.up (by norm_num))
  exact (x.cancel k (prime_nz (s.mono fun _ e => e.dst.ap)) (mul_ne_zero n n)).up (by norm_num)

variable (h : Context a q r b r c z D)
include h


lemma Context.qa : Order u N 1 (variableAt u q) :=
  h.order q (h.step.mono fun _ i => i.src.lq.le) (fun _ => Or.inl rfl)
lemma Context.ra : Order u N 1 (variableAt u r) :=
  h.order r (h.step.mono fun _ i => i.dst.lq.le) (fun _ => Or.inr (Or.inl rfl))
lemma Context.za : Order u N 1 (variableAt u z) :=
  h.order z (h.later.mono fun _ i => i.dst.lq.le) (fun _ => Or.inr (Or.inr rfl))

lemma Context.sa : Scale u N 2 (variableAt u a) := by
  intro β p
  filter_upwards [h.cap _ (sub_pos.mpr p),h.floors,
    eventually_rep_mk u (fun i => (a i:ℚ))] with i m f e
  change (variableAt u a).rep i=(a i:ℚ) at e
  rw [e,Rat.cast_natCast]
  change rate a i ≤ _
  linarith only [m,f.1]

lemma Context.sb : Scale u N 2 (variableAt u b) := next_small l h.step h.sa h.qa.2
lemma Context.sc : Scale u N 2 (variableAt u c) := next_small l h.later h.sb h.ra.2

#print axioms next_small
#print axioms Context.qa
#print axioms Context.ra
#print axioms Context.za
#print axioms Context.sa
#print axioms Context.sb
#print axioms Context.sc
end
end SigmaJac3
