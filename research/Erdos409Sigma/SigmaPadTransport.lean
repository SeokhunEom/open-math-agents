import SigmaPadEvery
import SigmaPadSpace
import SigmaPadMap

/-! Lift preimages of cubic relations through listed coefficients. -/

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

def Rows (u : Ultrafilter ℕ) (C : ℕ → I → I → ℚ) :=
  fun i => lift u (fun t => C t i)

structure Rules (u : Ultrafilter ℕ) (N : ℕ → ℕ) (Z : I → U u)
    (V : ℕ → (I → ℚ) → Prop) : Prop where
  small : Small u N plain V
  ok : ∀ᶠ i in u,Space (V i)
  vanish : ∀ E : ℕ → I → ℚ,Small u N plain E → (∀ᶠ i in u,V i (E i)) → form (lift u E) Z=0

theorem move {X : I → U u} (v : Relations u N Z V)
    (h : Small u N plain C) (a : ∀ i,form (Rows u C i) X=Z i) :
    Rules u N X (fun i => pushRows (V i) (C i)) := by
  refine ⟨(v.1.pair h).map (fun t => pushRows t.1 t.2),
    (laws v).mono fun i r => r.pushRows _,?_⟩
  intro E s t
  obtain ⟨d,g,r⟩ := SigmaTables.choose_entry
    (L:=fun _ (z : ((I → ℚ) → Prop) × (I → I → ℚ) × (I → ℚ)) (f : I → ℚ) => z.1 f ∧ combine f z.2.1=z.2.2) (v.1.pair (h.pair s)) t
  have m := (v.2 d g).mpr (r.mono fun _ g => g.1)
  have e : combine (lift u d) (Rows u C)=lift u E := by
    unfold Rows
    rw [combine_lift]
    exact funext fun j => mk_eq_mk.mpr (r.mono fun _ g => congrFun g.2 j)
  rw [←e,SigmaProbes.compose,show (fun i => form (Rows u C i) X)=Z from funext a,m]

theorem cube_move (v : Relations u N (tensor Z Z Z) W)
    (h : Small u N plain C) (a : ∀ i,form (Rows u C i) (row Y)=Z i) :
    Rules u N (tensor (row Y) (row Y) (row Y))
      (fun i => pushRows (W i) (third (C i))) := by
  apply move v (h.map third)
  intro j
  have e : Rows u (fun i => third (C i)) j=third (Rows u C) j := by
    funext t
    simp only [Rows,SigmaProbes.lift,third,SigmaProbes.tensor,←map_mul]
    rfl
  rw [e,third,SigmaProbes.product,a,a,a]
  rfl

#print axioms move
#print axioms cube_move
end
end SigmaPad
