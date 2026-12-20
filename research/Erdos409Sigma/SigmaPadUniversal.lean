import SigmaPadPull
import SigmaPadProtect

/-! Guard all chains in the given tensor kernel at any fixed prime. -/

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

lemma Anchor.move (g : Anchor p u N (sample Z) E)
    (c : Small u N plain C)
    (t : ∀ᶠ i in u,evaluate (C i) (sample (row Y) i)=sample Z i) :
    Anchor p u N (sample (row Y)) (fun i => combine (E i) (C i)) := by
  refine ⟨(g.1.pair c).map (fun a => combine a.1 a.2),?_⟩
  filter_upwards [t,g.2] with i a b
  rwa [map_eval,a]

theorem universal (l : Tendsto N u atTop) (p : ℕ) [Fact p.Prime]
    (v : LinearIndependent (Tables l) Z)
    (b : ∀ᶠ i in u,SigmaMinor.Bounded (N i^5) (sample Z i))
    (s : Relations u N (tensor Z Z Z) W)
    (o : Anchor p u N (sample Z) E) (a : Anchor p u N (sample Z) D)
    (q : Anchor p u N (sample Z) H) :
    ∃ G : ℕ → I → ℚ,Small u N plain G ∧
      ∀ᶠ i in u,Guard p (W i) (sample Z i) (E i) (D i) (H i) (G i) := by
  obtain ⟨Y,w,m⟩ := SigmaShift.can p l I Z v b
  obtain ⟨B,c,t⟩ := SigmaShift.exchange v w m
  let C i k := sample (B k) i
  have r : Small u N plain C :=
    SigmaLookup.tuple fun k => SigmaLookup.tuple fun j => c k j
  have h (k) : form (Rows u C k) (row Y)=Z k := by
    change form (lift u (sample (B k))) (row Y)=_
    rw [lift_sample,t]
  have e : ∀ᶠ i in u,evaluate (C i) (sample (row Y) i)=sample Z i := by
    have f (k : I) : ∀ᶠ i in u,form (C i k) (sample (row Y) i)=sample Z i k := by
      apply mk_eq_mk.mp
      rw [←form_lift,lift_sample (row Y)]
      exact (h k).trans (mk_rep _).symm
    exact (eventually_all.mpr f).mono fun _ y => funext y
  obtain ⟨G,d,f⟩ := protect w (cube_move s r h) (o.move r e) (a.move r e) (q.move r e)
  refine ⟨_,(r.pair d).map (fun z => evaluate z.1 z.2),?_⟩
  filter_upwards [e,f] with i z u
  rw [←z]
  exact u.back

#print axioms Anchor.move
#print axioms universal
end
end SigmaPad
