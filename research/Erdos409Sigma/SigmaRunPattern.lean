import SigmaRunAffine

/-! Count a transition if two more affine images have three distinct prime square bases at the output. The two images may come from outside the original run. -/

namespace SigmaLong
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
open SigmaDense (level)
open SigmaShift (Free Equivalent Similar Proportional base)
open SigmaLabels (select)
open SigmaEnvelope (Cap)
variable {u : Ultrafilter ℕ} {N B x y q a r b z c : ℕ → ℕ}
variable {i j k d m n : ℕ}

def Copy (B N q a r b s : ℕ) : Prop :=
  N<s ∧ s.Prime ∧ ∃ x y z : ℕ,
    z*s^2+1=(y+1)*(x^2+x+1) ∧ Fit B q x ∧ Fit B a y ∧ Fit B r s ∧ Fit B b z

def Pattern (B N q a r b : ℕ) : Prop :=
  ∃ s t : ℕ,r≠s ∧ r≠t ∧ s≠t ∧ Copy B N q a r b s ∧ Copy B N q a r b t

lemma edge (e : ∀ᶠ i in u,b i*r i^2+1=(a i+1)*(q i^2+q i+1)) :
    base (variableAt u q) (variableAt u a) (variableAt u r) (variableAt u b) := by
  let f (x : ℕ → ℕ) : ℕ → ℚ := fun i => (x i:ℚ)
  have h : liftQ u (f b*(f r)^2+1)=liftQ u ((f a+1)*((f q)^2+f q+1)) := by
    apply mk_eq_mk.mpr
    filter_upwards [e] with i v
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.one_apply,f]
    exact_mod_cast v
  simp only [map_add,map_mul,map_pow,map_one] at h
  exact h

lemma image (l : Tendsto N u atTop) (p : Cap B)
    (e : ∀ᶠ i in u,Copy (B (N i)) (N i) (q i) (a i) (r i) (b i) (z i)) :
    ∃ q' a' b',base q' a' (variableAt u z) b' ∧
      Similar (Base l) (variableAt u q) (variableAt u a) (variableAt u r) (variableAt u b)
        q' a' (variableAt u z) b' := by
  obtain ⟨x,w⟩ := select (e.mono fun _ h => h.2.2)
  obtain ⟨y,g⟩ := select w
  obtain ⟨v,t⟩ := select g
  exact ⟨_,_,_,edge (t.mono fun _ h => h.1),fit l p (t.mono fun _ h => h.2.1),
    fit l p (t.mono fun _ h => h.2.2.1),fit l p (t.mono fun _ h => h.2.2.2.1),
    fit l p (t.mono fun _ h => h.2.2.2.2)⟩

theorem exclude (l : Tendsto N u atTop) (p : Cap B)
    (g : Free (Base l) (variableAt u q) (variableAt u a))
    (h : Free (Base l) (variableAt u r) (variableAt u b))
    (v : ∀ᶠ i in u,b i*r i^2+1=(a i+1)*(q i^2+q i+1))
    (pr : ∀ᶠ i in u,N i<r i ∧ (r i).Prime)
    (y : ∀ᶠ i in u,Pattern (B (N i)) (N i) (q i) (a i) (r i) (b i)) : False := by
  unfold Pattern at y
  obtain ⟨s,d⟩ := select y
  obtain ⟨t,f⟩ := select d
  obtain ⟨_,_,_,e₁,w₁⟩ := image l p (f.mono fun _ a => a.2.2.2.1)
  obtain ⟨_,_,_,e₂,w₂⟩ := image l p (f.mono fun _ a => a.2.2.2.2)
  rcases SigmaShift.triple g h (edge v) e₁ e₂ w₁ w₂ with i|i|i
  · exact different l ((pr.and f).mono fun _ w =>
      ⟨w.1.1.le,w.1.2,w.2.2.2.2.1.2.1,w.2.1⟩) i
  · exact different l ((pr.and f).mono fun _ w =>
      ⟨w.1.1.le,w.1.2,w.2.2.2.2.2.2.1,w.2.2.1⟩) i
  exact different l (f.mono fun _ w =>
    ⟨w.2.2.2.1.1.le,w.2.2.2.1.2.1,w.2.2.2.2.2.1,w.2.2.1⟩) i

#print axioms edge
#print axioms image
#print axioms exclude
end
end SigmaLong
