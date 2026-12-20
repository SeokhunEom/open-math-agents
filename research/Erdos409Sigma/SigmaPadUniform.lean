import SigmaPadJets
import SigmaPadRead

/-! Finite elimination promotes pointwise vanishing to a uniform rational estimate. -/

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

lemma Rules.fading (v : Rules u N (row Y) V) (t : Jets Y F J)
    (g : Small u N plain E) (h : ∀ᶠ i in u,V i (E i)) (b : ∀ᶠ i in u,Box p (E i) 1)
    (n : ℕ) (s : lift u D=row (J n)) :
    Fading p u N (fun i => form (E i) (D i)) := by
  have m (j) : lift u E j∈A p l :=
    (mkA _ _).mpr (cheap l (b.mono fun _ h => h j))
  let r : I → A p l := fun j => ⟨_,m j⟩
  have q := jets_rel J t r (SigmaProbes.tables l g) (v.vanish _ g h) n
  refine (fades (x:=form r (J n)) ?_).mp q
  rw [←form_lift,s]
  exact (SigmaShift.lift_form r).symm

lemma Rules.estimate (v : Rules u N (row Y) V) (t : Jets Y F J)
    (n : ℕ) (s : lift u D=row (J n)) (d : Light p u N j) :
    ∀ᶠ i in u,∀ e,V i e → ∀ c : ℚ,0< c → Box p e ((p:ℚ)^j i*c) →
      padicNorm p (form e (D i))< c := by
  have a (r : Finset I) (z : I) :
      ∀ᶠ i in u,padicNorm p (form (pick p (V i) r z) (D i))<((p:ℚ)^j i)⁻¹ := by
    have y := v.ok.mono fun _ w => chosen w p r z
    exact v.fading t (v.small.map fun H => pick p H r z)
      (y.mono fun _ a => a.1) (y.mono fun _ a => a.2) n s j d
  filter_upwards [v.ok,eventually_all.mpr (fun r => eventually_all.mpr (a r))] with i h w
  exact fun _ b _ c x => full h (positive _ _) w b c x

#print axioms Rules.fading
#print axioms Rules.estimate
end
end SigmaPad
