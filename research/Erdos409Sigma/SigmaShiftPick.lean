import SigmaShiftRequirements
import SigmaShiftWidth

/-! A diagonal choice reaches all fixed tolerances with a bounded coarsened residual. -/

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

structure Pick (P : Plan x Y d) (s : ℕ → ℕ) : Prop where
  large : Tendsto s u atTop
  valid : ∀ᶠ i in u,Checks P i (s i)

def which (P : Plan x Y d) (s : ℕ → ℕ) (i : ℕ) := P.j (s i) i
def actual (P : Plan x Y d) (s : ℕ → ℕ) (i : ℕ) := sample (P.f (s i)) i

lemma Pick.slow (h : Pick P s) : Dash u N (which P s) :=
  low_exponent l (p:=p) (d:=d) (h.valid.mono fun _ t => t.1)

lemma Pick.catches (h : Pick P s) (k : ℕ) :
    Light p u N (P.j k-which P s) := by
  intro w
  filter_upwards [h.valid,h.large.eventually (eventually_ge_atTop (max k w))] with i y d
  have z := (y.2.2 k (mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _ |>.trans d)))).1
  exact (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    ((le_max_right _ _).trans d)).trans z

lemma Pick.fits (h : Pick P s) :
    cost x Y (which P s) (lift u (actual P s))∈A p l := by
  rw [←pay_eq,mkA]
  refine ⟨fun i => order p (Pay P (s i) i),?_,.of_forall fun _ => upper _ _⟩
  intro w
  filter_upwards [h.valid,h.large.eventually (eventually_ge_atTop w)] with i y t
  exact (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos) t).trans y.2.1

#print axioms Pick.slow
#print axioms Pick.catches
#print axioms Pick.fits
end
end SigmaShift
