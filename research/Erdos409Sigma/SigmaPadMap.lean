import SigmaPadEliminate

/-! Transport the entire tensor equation by a linear change of coordinates. -/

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
open SigmaCoarse SigmaPeak
open SigmaShift (line row)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
variable {V : ℕ → (I → ℚ) → Prop} {m n : ℕ} {Y : I → A p l}
variable {E D H : ℕ → I → ℚ} {J : ℕ → I → A p l} {F : SigmaJets.System (K p l)}
variable {C : ℕ → I → I → ℚ} {W : ℕ → (Cube I → ℚ) → Prop}
variable {B : I → I → U u} {R : Type} [CommRing R]

def pushRows (V : (I → ℚ) → Prop) (C : I → I → ℚ) (e : I → ℚ) :=
  ∃ d,V d ∧ combine d C=e

theorem Space.pushRows {V : (I → ℚ) → Prop} (h : Space V) (C : I → I → ℚ) :
    Space (SigmaPad.pushRows V C) := by
  refine ⟨⟨0,h.zero,?_⟩,?_,?_⟩
  · ext; simp [combine,form]
  · rintro _ _ ⟨x,v,rfl⟩ ⟨y,w,rfl⟩
    exact ⟨_,h.sub v w,funext fun _ => form_sub _ _ _⟩
  rintro a _ ⟨x,v,rfl⟩
  exact ⟨_,h.scale a v,funext fun _ => smul a _ _⟩

def third (C : I → I → R) (j : Cube I) := tensor (C j.1) (C j.2.1) (C j.2.2)

lemma tri_map (C : I → I → R) (a b c : I → R) :
    combine (tensor a b c) (third C) = tensor (combine a C) (combine b C) (combine c C) :=
  funext fun j => trilinear a b c (fun i => C i j.1) (fun i => C i j.2.1) (fun i => C i j.2.2)

theorem eq_map (C : I → I → R) (o a q b r : I → R) :
    combine (equation o a q b r) (third C)=
      equation (combine o C) (combine a C) (combine q C) (combine b C) (combine r C) := by
  have add (s t : Cube I → R) :
      combine (s+t) (third C)=combine s (third C) + combine t (third C) :=
    funext fun _ => form_add _ _ _
  have sub (s t : Cube I → R) :
      combine (s-t) (third C)=combine s (third C) - combine t (third C) :=
    funext fun _ => form_sub _ _ _
  have h : combine (a+o) C=combine a C + combine o C :=
    funext fun _ => form_add _ _ _
  simp only [SigmaProbes.equation,add,sub,tri_map,h]

#print axioms Space.pushRows
#print axioms tri_map
#print axioms eq_map
end
end SigmaPad
