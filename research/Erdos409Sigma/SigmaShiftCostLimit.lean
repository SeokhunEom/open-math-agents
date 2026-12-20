import SigmaShiftLog
import SigmaShiftPlan

/-! Subpower losses compose with bounds at arbitrarily small positive exponents. -/

namespace SigmaShift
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
open SigmaTables (Broad constants plain atIndex)
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
open SigmaProbes (sample lift lift_sample form_lift)
open SigmaCoarse
variable {q b₀ d : ℕ} {X Y : I → A p l} {e f g : I → U u} {r t : ℕ → ℕ}
variable {P : Plan x Y d} {G : ℕ → I → ℚ} {s : ℕ → ℕ}

theorem small_loss {F : ℕ → ℕ → ℕ}
    (g : ∀ n,Close p u N j (F n) (n*2)) (t : ∀ n,Light p u N (F n-k)) :
    Light p u N (j-k) := by
  intro n
  filter_upwards [g n,t n (n*2)] with i a b
  have v : (j-k) i ≤ (j i-F n i)+(F n-k) i := by simp only [Pi.sub_apply];omega
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_right (Fact.out : p.Prime).one_le v) n).trans
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,pow_add,mul_pow,sq (N i)]
  exact Nat.mul_le_mul a b

lemma number (l : Tendsto N u atTop) (h : 0< d)
    (q : ∀ᶠ i in u,(p^j i)^d ≤ N i) : Small u N plain j := by
  apply Dash.small _ l
  apply low_exponent l (d:=1) (p:=p)
  filter_upwards [q] with i s
  rw [pow_one]
  exact (Nat.le_self_pow h.ne' _).trans s

#print axioms small_loss
#print axioms number
end
end SigmaShift
