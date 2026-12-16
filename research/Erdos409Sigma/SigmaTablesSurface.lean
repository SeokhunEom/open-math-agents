import SigmaTablesAxes

/-! Use only finitely many table parameters and keep the resulting field stable under the two derivatives. -/

namespace SigmaTables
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
open SigmaBracketBound (fieldAt finite_mem base_iff alg_deriv)
open SigmaJacobianPlane
open SigmaGenericPair (pair)
open SigmaOrbit (boundedHeight piece)
open SigmaThreeMin (Step)
variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y c s : U u} {S T A : Set (U u)} {k m : ℕ}
variable {z : Bool → U u} {H : ℕ → ℝ}
variable {P Q : Partial l}

def constantField (l : Tendsto N u atTop) : IntermediateField ℚ (U u) :=
  (constants l).toIntermediateField (fun t => by
    rw [show algebraMap ℚ (U u) t=(t:U u) by simp]
    exact SubfieldClass.ratCast_mem (constants l) t)

abbrev Surface (l : Tendsto N u atTop) (z : Bool → U u) :=
  adjoin (constants l) (Set.range z)


theorem presentation (a : IsAlgebraic (Surface l z) s) :
    ∃ A : Set (U u), A.Finite ∧ Set.range z ⊆ A ∧
      A ⊆ (constants l : Set (U u)) ∪ Set.range z ∧ s∈fieldAt A := by
  have h := (base_iff (K := constantField l) (A := Set.range z) (x := s)).mp a
  obtain ⟨T,f,i,m⟩ := finite_mem h
  refine ⟨T ∪ Set.range z,f.union (Set.finite_range z), Set.subset_union_right,
    Set.union_subset i Set.subset_union_right,?_⟩
  exact acl_mono (adjoin.mono ℚ _ _ Set.subset_union_left) (mem_acl.mpr m)

lemma within (a : A ⊆ (constants l : Set (U u)) ∪ Set.range z) (m : x∈fieldAt A) :
    IsAlgebraic (Surface l z) x := by
  apply (base_iff (K := constantField l) (A := Set.range z) (x := x)).mpr
  exact mem_acl.mp (acl_mono (adjoin.mono ℚ _ _ a) m)

lemma closed (a : A ⊆ (constants l : Set (U u)) ∪ Set.range z)
    (w : ∀ i,P (z i)=0 ∨ P (z i)=1) (m : x∈fieldAt A) :
    P x∈fieldAt A := by
  apply mem_acl.mpr
  have rt (q : ℚ) : P (algebraMap ℚ (U u) q)=0 :=
    P.map_algebraMap ⟨_,(constantField l).algebraMap_mem q⟩
  refine alg_deriv (raiseBase ℚ P rt) ?_ (mem_acl.mp m)
  intro y hy
  apply mem_acl.mp
  change P y ∈ fieldAt A
  rcases a hy with c | ⟨i,rfl⟩
  · have v : P y=0 := P.map_algebraMap ⟨y,c⟩
    rw [v]
    exact zero_mem _
  rcases w i with g|g
  · rw [g];exact zero_mem _
  rw [g];exact one_mem _

lemma axes.member (a : axes P Q z) (r : A ⊆ (constants l : Set (U u)) ∪ Set.range z)
    (ms : s∈fieldAt A) (mx : x∈fieldAt A) (my : y∈fieldAt A) :
    jac P Q s x y∈fieldAt A := by
  have hp (i) : P (z i)=0 ∨ P (z i)=1 := by
    cases i
    · exact Or.inl a.2.1
    exact Or.inr a.1
  have hq (i) : Q (z i)=0 ∨ Q (z i)=1 := by
    cases i
    · exact Or.inr a.2.2.2
    exact Or.inl a.2.2.1
  exact mul_mem ms (sub_mem (mul_mem (closed r hp mx) (closed r hq my))
    (mul_mem (closed r hq mx) (closed r hp my)))

#print axioms presentation
#print axioms within
#print axioms closed
#print axioms axes.member
end
end SigmaTables
