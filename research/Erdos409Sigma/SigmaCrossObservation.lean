import SigmaStripHeight

/-! Use any of the three other entries in one prime transition to witness variation of the second input. -/

namespace SigmaCross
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
open SigmaStrip
open SigmaDirections (Run Direction axes_pull axes_ind)
open SigmaSharedFrame (Plane)
open SigmaGenericPair (pair Diffuse)
variable {u v : Ultrafilter ℕ} {N M q a r b z c y f : ℕ → ℕ} {C : ℕ → ℕ}
variable {l : Tendsto N u atTop} {I : Type} {x : I → U v}

def Broad (u : Ultrafilter ℕ) (N q a r b : ℕ → ℕ) :=
  Rich u N q a ∨ ∃ y,Wide u N q y ∧ (y=a ∨ y=r ∨ y=b)

def Reach (u : Ultrafilter ℕ) (q a y : ℕ → ℕ) :=
  ∀ {v : Ultrafilter ℕ} {f : ℕ → ℕ} (_ : Tendsto f v u) {I : Type} (x : I → U v),
    variableAt v (q ∘ f)∈Hull x → variableAt v (a ∘ f)∈Hull x → variableAt v (y ∘ f)∈Hull x

def PlaneTest (u : Ultrafilter ℕ) (N q a : ℕ → ℕ) :=
  Rich u N q a ∨ ∃ y,Wide u N q y ∧ Reach u q a y

lemma Reach.swap (h : Reach u q a y) : Reach u a q y :=
  by intro _ _ p _ w k m; exact h p w m k

lemma reach (h : IsAlgebraic (Plane (variableAt u q) (variableAt u a)) (variableAt u y)) :
    Reach u q a y := by
  intro v f p I w m n
  have g : variableAt u y∈Hull (pair u q a) := by
    rw [Hull,SigmaTwoPartials.range]
    exact mem_acl.mpr h
  rw [←pull_at p]
  apply (hull_le (x:=pull p ∘ pair u q a) (y:=w) ?_) ((reflects (pull p)).mpr g)
  intro i
  rw [Function.comp_apply]
  cases i
  · rwa [←pull_at p] at n
  rwa [←pull_at p] at m

lemma Broad.plane (h : Broad u N q a r b) (e : Reach u q a r) (s : Reach u q a b) :
    PlaneTest u N q a := by
  rcases h with g|⟨y,t,rfl|rfl|rfl⟩
  · exact Or.inl g
  · exact .inr ⟨_,t,by intro _ _ _ _ _ _ m; exact m⟩
  · exact .inr ⟨_,t,e⟩
  exact .inr ⟨_,t,s⟩

lemma Free.replace (p : Free x (variableAt v (q ∘ f)) (variableAt v (y ∘ f)))
    (w : Tendsto f v u) (h : Reach u q a y) :
    Free x (variableAt v (q ∘ f)) (variableAt v (a ∘ f)) :=
  ⟨p.left,fun m => p.right (h w _ (axis (extend x _) (.inr ())) m)⟩

#print axioms Reach.swap
#print axioms reach
#print axioms Broad.plane
#print axioms Free.replace
end
end SigmaCross
