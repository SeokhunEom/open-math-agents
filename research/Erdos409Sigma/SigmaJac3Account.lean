import SigmaJac3Slack

/-! Charge the combined denominator budget and the real contribution separately. -/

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


def testAt (a q t r z : ℕ → ℕ) (X : Fin 3 → U u) (Y : U u) (i : ℕ) :=
  score (a i) (q i) (t i) (r i) (z i) (fun j => (X j).rep i) (Y.rep i)

lemma tiny_cost (m : ∀ j,X j∈regular l) (p : 0<ε) :
    ∀ᶠ i in u,∑ j,den ((X j).rep i) ≤ 3*(ε*rate N i) := by
  filter_upwards [eventually_all.mpr (fun j => SigmaSharp.negligible (m j) ε p)] with i e
  simpa using (sum_le_sum (s:=univ) fun j _ => e j)

lemma account {i M : ℕ} {E : ℝ}
    (d : ∑ j,den ((X j).rep i) ≤ 3*E) (p : 0≤before a q t r z i+rate N i+E)
    (h : rate N i≤log M+E) (k : loadAt a q t r z X Y i M≤E) :
    den (M*Y.rep i)≤9*E ∧ testAt a q t r z X Y i+rate N i≤8*E := by
  have m : before a q t r z i≤testAt a q t r z X Y i := le_max_left ..
  have n : 0≤ den (M*Y.rep i) := by rw [den_eq];exact cost_pos _
  change den (M*Y.rep i)-2*(∑ j,den ((X j).rep i)) +
    (testAt a q t r z X Y i+log M) ≤ E at k
  constructor <;> linarith only [d,p,h,k,m,n]

#print axioms tiny_cost
#print axioms account
end
end SigmaJac3
