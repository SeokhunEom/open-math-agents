import SigmaLabelsChoice

/-! Arithmetic operations on rational rules determined by a single label. -/

namespace SigmaLabels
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
open SigmaGenericPair (variableAt)
open SigmaFrame SigmaSharp Polynomial
variable {u : Ultrafilter ℕ} {N a q r z : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y : U u} {I J R S : Type} {d k m : ℕ}
variable {c : ℕ → J} {f : ℕ → R} {g : ℕ → S}

def Formula (u : Ultrafilter ℕ) (N a q r : ℕ → ℕ) (c : ℕ → J) (x : U u) :=
  ∃ (m : ℕ) (f : ℕ → Rule) (p : ℕ → ℚ),Known u N c f ∧ liftQ u p = x ∧
    ∀ᶠ i in u,Fits m (f i) ∧ Gives (f i) (args (a i) (q i) (r i)) (p i)

lemma scalar (p : ℕ → ℚ) (b : Known u N c p) :
    Formula u N a q r c (liftQ u p) := by
  refine ⟨0,_,p,b.map (fun t => ((MvPolynomial.C t,1) : Rule)),rfl,?_⟩
  exact .of_forall fun _ => by simp [Fits,Gives]

lemma proj (j : Fin 3) : Formula u N a q r c
    (liftQ u (fun i => args (a i) (q i) (r i) j)) := by
  refine ⟨1,_,_,⟨fun _ _ => ((MvPolynomial.X j,1) : Rule),.of_forall fun _ => rfl⟩,rfl,?_⟩
  exact .of_forall fun _ => by simp [Fits,Gives]

lemma Formula.add (s : Formula u N a q r c x) (t : Formula u N a q r c y) :
    Formula u N a q r c (x+y) := by
  obtain ⟨m,f,p,b,rfl,h⟩ := s
  obtain ⟨n,g,w,c,rfl,k⟩ := t
  refine ⟨m+n,_,p+w,(b.pair c).map (fun v => merge v.1 v.2),map_add _ _ _,?_⟩
  filter_upwards [h,k] with i u v using ⟨u.1.merge v.1,u.2.merge v.2⟩

lemma Formula.mul (s : Formula u N a q r c x) (t : Formula u N a q r c y) :
    Formula u N a q r c (x*y) := by
  obtain ⟨m,f,p,b,rfl,h⟩ := s
  obtain ⟨n,g,w,c,rfl,k⟩ := t
  refine ⟨m+n,_,p*w,(b.pair c).map (fun v => times v.1 v.2),map_mul _ _ _,?_⟩
  filter_upwards [h,k] with i u v using ⟨u.1.times v.1,u.2.times v.2⟩

lemma Formula.inv (s : Formula u N a q r c x) : Formula u N a q r c x⁻¹ := by
  by_cases e : x=0
  · rwa [e,inv_zero,←e]
  obtain ⟨m,f,p,b,rfl,h⟩ := s
  refine ⟨m,_,p⁻¹,b.map Prod.swap,mk_inv _,?_⟩
  filter_upwards [h,mk_ne_zero.mp e] with i u v using ⟨⟨u.1.2,u.1.1⟩,u.2.swap v⟩

#print axioms scalar
#print axioms proj
#print axioms Formula.add
#print axioms Formula.mul
#print axioms Formula.inv
end
end SigmaLabels
