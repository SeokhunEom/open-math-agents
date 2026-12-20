import SigmaShiftPick
import SigmaShiftCostLimit
import SigmaShiftRounded

/-! One row attains the best normalized exponent modulo a subpower loss. -/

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

lemma Pick.round (h : Pick P s) (v : I) :
    Small u N plain (fun i => roundAt p (actual P s i v)) := by
  apply can_round
  intro k w
  let t i := order p (Gap P (s i) k i v)
  let b i := (p:ℚ)^(P.j k i) / (p:ℚ)^which P s i * (P.f k v).rep i
  have a : ∀ᶠ i in u,(p^(t i))^k ≤ N i := by
    filter_upwards [h.valid,h.large.eventually (eventually_ge_atTop k)] with i f g
    exact (f.2.2 k (mem_range.mpr (Nat.lt_succ_of_le g))).2 v
  have sm : Small u N plain (P.f k v).rep := (P.ok k).known v
  have m : Small u N plain b :=
    (((P.ok k).low.small l).pair ((h.slow.small l).pair sm)).map fun z =>
      (p:ℚ)^z.1/(p:ℚ)^z.2.1*z.2.2
  exact ⟨b,t,m,number l w a,a.mono fun i z => ⟨z,upper p (Gap P (s i) k i v)⟩⟩

theorem Plan.attained (P : Plan x Y d) :
    ∃ j f,Good x Y j f ∧ ∀ k g,Good x Y k g → Light p u N (k-j) := by
  obtain ⟨s,t,w⟩ := SigmaRange.chooseTime l P.valid
  have h : Pick P s := ⟨t,w⟩
  refine ⟨which P s,lift u (roundedRow p (actual P s)),⟨h.slow,?_,change h.fits⟩,?_⟩
  · exact fun i => read_mk.mpr (h.round i)
  intro k g r
  exact small_loss (fun n => P.best n _ _ r) h.catches

#print axioms Pick.round
#print axioms Plan.attained
end
end SigmaShift
