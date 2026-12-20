import SigmaWaveIndependent

/-! Algebraic closure over an arbitrary subfield can be computed by including it in the generating set over the rationals. -/

namespace SigmaWave
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain constants)
open SigmaLookup (lookup Short Small mem_lookup)
open SigmaGenericPair (variableAt)
open SigmaWidePath (Tables)
variable {u : Ultrafilter ℕ} {M L R : ℕ → ℕ} {l : Tendsto M u atTop}
variable {X : Type} {f : ℕ → X} {k : ℕ} {C : ℕ → Finset ℕ} {j n : ℕ}
variable {r : Tendsto R u atTop}
open IntermediateField
open OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl field)
open SigmaLookup (rate_top)
open SigmaBox (Natural locus)
variable {T S : Set (U u)} {x : U u} {I : Type} {z : I → U u}

def asField (K : Subfield (U u)) : IntermediateField ℚ (U u) :=
  K.toIntermediateField fun t => by
    rw [show algebraMap ℚ (U u) t=(t:U u) by simp]
    exact SubfieldClass.ratCast_mem K t

lemma base {K : Subfield (U u)} :
    x∈(adjoin K T).acl ↔ x∈cl ((K : Set (U u)) ∪ T) := by
  rw [mem_acl,mem_acl]
  exact SigmaBracketBound.base_iff (K:=asField K)

lemma replace (l : Tendsto M u atTop) (w : T⊆(field l S : Set (U u))) :
    cl ((Tables l : Set (U u)) ∪ T)≤ cl ((Tables l : Set (U u)) ∪ S) := by
  let F := cl ((Tables l : Set (U u)) ∪ S)
  have g : T⊆(F : Set (U u)) := by
    intro x h
    have e : (constants l : Set (U u))⊆(Tables l : Set (U u)) :=
      fun _ v => (SigmaTables.mem_constants.mp v).2
    exact acl_mono (adjoin.mono ℚ _ _ (Set.union_subset_union e (Set.Subset.rfl)))
      (base.mp (w h))
  refine le_trans (acl_mono (adjoin_le_iff.mpr (Set.union_subset ?_ g))) (acl_acl _).le
  exact fun x v => le_acl _ (subset_adjoin ℚ _ (.inl v))

#print axioms base
#print axioms replace
end
end SigmaWave
