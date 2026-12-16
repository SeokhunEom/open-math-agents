import SigmaDoubleLabels

/-! Find one finite list of parameters and transport agreement with the coordinate partials. -/

namespace SigmaDouble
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
open SigmaTables (Broad plain coords input)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {N a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ}
open SigmaUltralog (Z)
open SigmaTables (constants Partial Surface)
open SigmaGenericPair (pair)
open SigmaThreeMin (Step)
variable {b r : ℕ → ℕ} {T : Set (U u)} {X Y : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample} {P Q : Partial l}

abbrev carrier (T : Set (U u)) (a q : ℕ → ℕ) := T ∪ Set.range (pair u a q)

lemma finite_parameters (ax : IsAlgebraic (Surface l (pair u a q)) X)
    (ay : IsAlgebraic (Surface l (pair u a q)) Y) :
    ∃ T : Set (U u),T.Finite ∧ T ⊆ constants l ∧ X∈closureOf (carrier T a q) ∧
      Y∈closureOf (carrier T a q) := by
  obtain ⟨A,f,_,i,p⟩ := SigmaTables.presentation ax
  obtain ⟨B,g,_,j,t⟩ := SigmaTables.presentation ay
  let T := (A ∪ B) ∩ (constants l : Set (U u))
  have e : A ∪ B ⊆ carrier T a q := by
    intro y hy
    rcases (Set.union_subset i j) hy with c|c
    · exact Or.inl ⟨hy,c⟩
    exact Or.inr c
  exact ⟨T,(f.union g).inter_of_left _,Set.inter_subset_right,
    acl_mono (adjoin.mono ℚ _ _ (Set.Subset.trans Set.subset_union_left e)) p,
    acl_mono (adjoin.mono ℚ _ _ (Set.Subset.trans Set.subset_union_right e)) t⟩

def rationalDer (P : Partial l) := SigmaJacobianPlane.raiseBase ℚ P
  (fun x => P.map_algebraMap ⟨_,(SigmaTables.constantField l).algebraMap_mem x⟩)

lemma matches_pair (g : Tendsto f v u) (h : T ⊆ constants l)
    (ax : SigmaTables.axes P Q (pair u a q)) (m : ∀ t∈T,pull g t∈Hull (Z v s)) :
    Match (Z v s) (variableAt v (a ∘ f)) (variableAt v (q ∘ f))
      (pull g) (carrier T a q) (rationalDer P) (rationalDer Q) := by
  rintro _ (ht|⟨i,rfl⟩)
  · exact Or.inl ⟨m _ ht,P.map_algebraMap ⟨_,h ht⟩,Q.map_algebraMap ⟨_,h ht⟩⟩
  cases i
  · exact Or.inr (Or.inr ⟨pull_at g _,ax.2.1,ax.2.2.2⟩)
  exact Or.inr (Or.inl ⟨pull_at g _,ax.1,ax.2.2.1⟩)

#print axioms finite_parameters
#print axioms matches_pair
end
end SigmaDouble
