import SigmaShiftSample
import SigmaShiftPlan

/-! The simultaneous conditions at a fixed tolerance are valid on a large set. -/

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

def Pay (P : Plan x Y d) (m i : ℕ) :=
  pay p (x.rep i) (sample (row Y) i) (P.j m i) (sample (P.f m) i)
def Gap (P : Plan x Y d) (m k i : ℕ) (v : I) :=
  delta p (P.j m i) (P.j k i) ((P.f m v).rep i) ((P.f k v).rep i)

def Checks (P : Plan x Y d) (i m : ℕ) :=
  p^(P.j m i)≤ N i^d ∧ (p^order p (Pay P m i))^m ≤ N i ∧
    ∀ k ∈ range (m+1),(p^(P.j k i-P.j m i))^m ≤ N i ∧
      ∀ v,(p^order p (Gap P m k i v))^k ≤ N i

lemma Plan.valid (P : Plan x Y d) (m : ℕ) : ∀ᶠ i in u,Checks P i m := by
  have y : liftQ u (Pay P m) ∈ A p l := by
    unfold Pay
    rw [pay_eq, lift_sample]
    exact (P.ok m).fit
  obtain ⟨r,t,h⟩ := (mkA _ _).mp y
  apply (P.bound m).and
  apply Filter.Eventually.and
  · filter_upwards [t m,h] with i a b
    exact (Nat.pow_le_pow_left (power_bound b) m).trans a
  rw [eventually_all_finset]
  intro k _
  apply (upgrade (P.best m _ _ (P.ok k)) (by omega : m ≤ m*2)).and
  apply eventually_all.mpr
  intro v
  apply narrow l (j:=P.j m-P.j k) _ (P.best k _ _ (P.ok m))
  unfold Gap
  rw [delta_eq]
  exact pairedRows P.indep (P.ok m) (P.ok k) v

#print axioms Plan.valid
end
end SigmaShift
