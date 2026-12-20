import SigmaTrack2Check

/-! In this case only finite equation types remain to apply the abstract recurrence theorem. -/

namespace SigmaTrack3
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
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (exps expansion witness)
open SigmaCoding3 (Quad)
open SigmaWidePath (Tables suffix indexed select)
open SigmaConvert3 (Idx State transform)
open SigmaGenericPair (pair)
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
open SigmaTripleStep (space chart Free Independent Cap Limited)
open SigmaJac3 (triple)
open SigmaTables (coords)
open SigmaThreeMin (Step)
variable {v w : ℤ}
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaTables (ringAt)
variable {t : Track u N} {W : Submodule (constants l) (U u)}
variable {x y s Y : U u} {i : ℤ}

def Track.Plane.path (H : t.Plane l) : SigmaControlled.Route (constants l) where
  A i := variableAt u (t.A i)
  Q i := variableAt u (t.Q i)
  T := (ringAt l).toSubring
  Low x := Low u t.box x ∧ x∈t.hull l
  Fit x := Fit u t.box (width (H.rigid.choose+1) N) x ∧ x∈t.hull l
  nz := t.nz
  step := t.edge
  base := fun _ h => (ringAt l).algebraMap_mem ⟨_,h⟩
  coords := fun _ => ⟨SigmaTables.includes (l:=l) (nat_mem l _),SigmaTables.includes (l:=l) (nat_mem l _)⟩
  low i := ⟨⟨(t.low i l).1,(t.mem l i).1⟩,⟨(t.low i l).2,(t.mem l i).2⟩⟩
  limit := limited_mem (t.hull l) (Nat.succ_ne_zero _) (t.bound_box l)
  check := fun _ f _ _ c h _ _ _ _ a b g d m n _ _ x y s z =>
    H.check H.rigid.choose_spec f c h a b g d m n x.1 y.1 s z

theorem Track.Plane.structured (H : t.Plane l) (v : SigmaControlled.Types H.path) :
    SigmaControlled.Structured H.path := by
  refine ⟨⟨Module.finrank (constants l) (t.hull l),?_⟩,v⟩
  intro m
  exact ⟨-(m:ℤ),by omega,t.hull l,H.finite,le_rfl,SigmaControlled.hull_le fun i _ _ => t.mem l i⟩

#print axioms Track.Plane.path
#print axioms Track.Plane.structured
end
end SigmaTrack3
