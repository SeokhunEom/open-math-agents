import SigmaPadProducts
import SigmaPadUniform

/-! Taylor products certify the cubic estimates on every admissible row. -/

namespace SigmaPad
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
open SigmaProbes
open SigmaProbes (lift sample form combine compose tables equation tensor)
open SigmaCoarse SigmaPeak
open SigmaShift (line row)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
variable {V : ℕ → (I → ℚ) → Prop} {m n : ℕ} {Y : I → A p l}
variable {E D H : ℕ → I → ℚ} {J : ℕ → I → A p l} {F : SigmaJets.System (K p l)}
variable {C : ℕ → I → I → ℚ} {W : ℕ → (Cube I → ℚ) → Prop}
variable {B : I → I → U u} {R : Type} [CommRing R]

theorem Rules.accurate (v : Rules u N (tensor (row Y) (row Y) (row Y)) W)
    (t : Jets Y F J) (d : Light p u N j) (m : ℕ) :
    ∀ᶠ i in u,∀ e,W i e → Accurate p m (raw J i) ((p:ℚ)^j i) e := by
  rw [←val_tri] at v
  have a (n : Fin (3*m+1)) := v.estimate t.third n (read_cube J n) (d.mul 3)
  filter_upwards [eventually_all.mpr a] with i g
  intro e s c h b n y
  refine g ⟨n,Nat.lt_succ_of_le y⟩ e s c (zero_lt_one.trans h) ?_
  rwa [pow_mul]

#print axioms Rules.accurate
end
end SigmaPad
