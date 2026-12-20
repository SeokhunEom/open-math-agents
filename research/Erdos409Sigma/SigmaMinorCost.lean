import SigmaMinorRich

/-! The p-adic coefficient of every integral linear observation has polynomial size. -/

namespace SigmaMinor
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
variable [DecidableEq I] {B : ℕ → ℕ} {X F : ℕ → I → ℚ}

omit [DecidableEq I] in
theorem local_bound (p : ℕ) [Fact p.Prime] (h : LinearIndependent (Tables l) Z)
    (b : Small u N plain B) (g : ∀ᶠ i in u,Bounded (B i) (sample Z i))
    {e : I → U u} (m : ∀ j,e j∈Tables l)
    (s : ∀ᶠ i in u,padicNorm p ((form e Z).rep i)≤1) :
    ∀ᶠ i in u,∀ j,padicNorm p ((e j).rep i) ≤ (cap I (B i):ℚ) := by
  classical
  let P := fun i v => padicNorm p (form (sample e i) v)≤1
  have t : Small u N plain (sample e) := SigmaLookup.tuple fun j => (m j)
  have a : ∀ᶠ i in u,P i (sample Z i) := by
    have d := form_lift (u:=u) (sample Z) (sample e)
    rw [lift_sample,lift_sample] at d
    filter_upwards [s,mk_eq_mk.mp ((mk_rep _).trans d)] with i hi w
    unfold P
    rw [←w]
    exact hi
  have j := rich (l:=l) (X:=sample Z) (by rwa [lift_sample]) b g P
    (t.map (fun f v => padicNorm p (form f v)≤1)) a
  filter_upwards [j] with i hi
  obtain ⟨H,y,z,f⟩ := hi
  exact estimate y z (x:=sample e i) f

#print axioms local_bound
end
end SigmaMinor
