import SigmaCrossSurfaces
import SigmaCrossBounds

/-! All translated coordinate charts agree on the integral span. -/

namespace SigmaCrossPath
open SigmaCross (SmallChain independent budget scope room)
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
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)
open SigmaLocalization (chart chart_mem)
open SigmaPackBox (Low Fit)

abbrev Track.ring (l : Tendsto N u atTop) := chart l (t.A 0) (t.Q 0)

lemma Track.integral (l : Tendsto N u atTop) (b : Bool) :
    pair u (t.A v) (t.Q v) b∈t.ring l := by
  refine chart_mem.mpr ⟨⟨t.inside 0 l v b,t.bounded v l b⟩,?_⟩
  cases b
  · exact SigmaTables.includes (nat_mem l _)
  exact SigmaTables.includes (nat_mem l _)

lemma Track.normal (l : Tendsto N u atTop) {x : U u} (g : x∈t.ring l) :
    x∈chart l (t.A v) (t.Q v) := by
  obtain ⟨⟨a,b⟩,d⟩ := chart_mem.mp g
  exact chart_mem.mpr ⟨⟨by change x∈t.surface v l;rw [t.equal 0 l v];exact a,b⟩,d⟩

lemma Track.edge (l : Tendsto N u atTop) :
    SigmaCorrespondence.Step (variableAt u (t.A v)) (variableAt u (t.Q v))
      (variableAt u (t.A (v+1))) (variableAt u (t.Q (v+1))) := by
  obtain ⟨_,_,e⟩ := t.window v l
  exact SigmaBracketBound.step e.step

lemma Track.place (l : Tendsto N u atTop) {x : U u} (b : x∈constants l) : x∈place u (t.Q v) := by
  obtain ⟨_,_,a⟩ := t.window (v-1) l
  rw [show v-1+1=v by omega] at a
  exact a.ring (SigmaJoint.scalar b)

#print axioms Track.integral
#print axioms Track.normal
#print axioms Track.edge
#print axioms Track.place
end
end SigmaCrossPath

/-! A single six-variable polynomial relation bounds the linear rank for intervals of all lengths. -/

namespace SigmaCrossPath
open SigmaCross (SmallChain independent budget scope room)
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
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)

abbrev rankLimit (e : ℕ) := SigmaLinear.limit 6 (budget e) 5

lemma Track.dependent (l : Tendsto N u atTop) (g : Fin (rankLimit e) → ℤ × Bool) :
    ¬LinearIndependent (constants l) (fun j => variableAt u (pick t (g j))) := by
  intro z
  obtain ⟨v,k,w⟩ := t.available g
  obtain ⟨p,n,r⟩ := SigmaRank.polynomial k
  let y := fun i j => (pick t (g j) i:ℤ)
  have h : ∀ᶠ i in u,∀ e : Fin 6 → Fin (rankLimit e),
      MvPolynomial.eval (SigmaLinear.rational (y i) ∘ e) p=0 := by
    filter_upwards [t.run v (k+1),l.eventually (eventually_ge_atTop 256)] with i c b
    intro e
    simpa only [SigmaLinear.rational,Function.comp_def,y,Nat.cast_zero,sub_zero,Int.cast_natCast]
      using r b c.1 c.2 (fun j => pick t (g (e j)) i) (fun _ => 0)
        (fun j => w _ _) (fun _ => Or.inl rfl)
  obtain ⟨j,b,e₁⟩ := SigmaLookup.linear l (budget e) (by decide : 0 < 5) y (t.bound g) p n h
  apply e₁
  simp only [y,Int.cast_natCast]
  have a (i : Fin (rankLimit e)) : variableAt u (pick t (g i))∈t.surface v l := by
    have x := t.inside v l (g i).1 (g i).2
    cases e : (g i).2
    · rw [show pick t (g i) = t.Q (g i).1 by funext j;simp [pick,e]]
      simpa [pair,e] using x
    rw [show pick t (g i) = t.A (g i).1 by funext j;simp [pick,e]]
    simpa [pair,e] using x
  exact SigmaTables.transport (t.generic v l j b) (fun i => mem_acl.mp (a i)) z

#print axioms Track.dependent
end
end SigmaCrossPath

/-! A single finite-dimensional space over the constants contains all coordinates of the two-sided word. -/

namespace SigmaCrossPath
open SigmaCross (SmallChain independent budget scope room)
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
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)

lemma Track.space (l : Tendsto N u atTop) :
    ∃ W : Submodule (constants l) (U u),FiniteDimensional (constants l) W ∧
      ∀ i,variableAt u (t.A i)∈W ∧ variableAt u (t.Q i)∈W := by
  let y := fun j => variableAt u (pick t j)
  let W := Submodule.span (constants l) (Set.range y)
  refine ⟨W,?_,fun i => ⟨Submodule.subset_span ⟨(i,true),rfl⟩,
    Submodule.subset_span ⟨(i,false),rfl⟩⟩⟩
  obtain ⟨κ,p,_,s,h⟩ := exists_linearIndependent' (constants l) y
  have : Finite κ := by
    by_contra! k
    let f : Fin (rankLimit e) → κ := fun i => Infinite.natEmbedding κ i.val
    have inj : Function.Injective f := (Infinite.natEmbedding κ).injective.comp Fin.val_injective
    exact t.dependent l (p ∘ f) (h.comp _ inj)
  unfold W
  rw [←s]
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

#print axioms Track.space
end
end SigmaCrossPath
