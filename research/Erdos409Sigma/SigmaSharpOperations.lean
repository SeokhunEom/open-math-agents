import SigmaSharpRules

/-! Subpower lists of bounded-degree rational rules are closed under field operations. -/

namespace SigmaSharp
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
variable {u : Ultrafilter ℕ} {N a q r z : ℕ → ℕ} {l : Tendsto N u atTop}
variable {k m n d j : ℕ}
open SigmaTables (Broad plain constants atIndex)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ} {x y : U u}

def args (a q r : ℕ) : Fin 3 → ℚ := ![(a:ℚ),(q:ℚ),(r:ℚ)]

def Available (u : Ultrafilter ℕ) (N a q r : ℕ → ℕ) (x : U u) :=
  ∃ (m : ℕ) (f : ℕ → Rule) (p : ℕ → ℚ),Small u N plain f ∧ liftQ u p = x ∧
    ∀ᶠ i in u,Fits m (f i) ∧ Gives (f i) (args (a i) (q i) (r i)) (p i)

lemma scalar (p : ℕ → ℚ) (b : Small u N plain p) :
    Available u N a q r (liftQ u p) := by
  refine ⟨0,_,p,b.map (fun t => ((MvPolynomial.C t,1) : Rule)),rfl,?_⟩
  exact .of_forall fun _ => by simp [Fits,Gives]

lemma proj (j : Fin 3) : Available u N a q r
    (liftQ u (fun i => args (a i) (q i) (r i) j)) := by
  refine ⟨1,_,_,table u N plain (fun _ _ => ((MvPolynomial.X j,1) : Rule)),rfl,?_⟩
  exact .of_forall fun _ => by simp [Fits,Gives]

lemma Available.add (s : Available u N a q r x) (t : Available u N a q r y) :
    Available u N a q r (x+y) := by
  obtain ⟨m,f,p,b,rfl,h⟩ := s
  obtain ⟨n,g,w,c,rfl,k⟩ := t
  refine ⟨m+n,_,p+w,(b.pair c).map (fun v => merge v.1 v.2),map_add _ _ _,?_⟩
  filter_upwards [h,k] with i u v using ⟨u.1.merge v.1,u.2.merge v.2⟩

lemma Available.mul (s : Available u N a q r x) (t : Available u N a q r y) :
    Available u N a q r (x*y) := by
  obtain ⟨m,f,p,b,rfl,h⟩ := s
  obtain ⟨n,g,w,c,rfl,k⟩ := t
  refine ⟨m+n,_,p*w,(b.pair c).map (fun v => times v.1 v.2),map_mul _ _ _,?_⟩
  filter_upwards [h,k] with i u v using ⟨u.1.times v.1,u.2.times v.2⟩

lemma Available.inv (s : Available u N a q r x) : Available u N a q r x⁻¹ := by
  by_cases e : x=0
  · rwa [e,inv_zero,←e]
  obtain ⟨m,f,p,b,rfl,h⟩ := s
  refine ⟨m,_,p⁻¹,b.map Prod.swap,mk_inv _,?_⟩
  filter_upwards [h,mk_ne_zero.mp e] with i u v using ⟨⟨u.1.2,u.1.1⟩,u.2.swap v⟩

#print axioms scalar
#print axioms proj
#print axioms Available.add
#print axioms Available.mul
#print axioms Available.inv
end
end SigmaSharp
