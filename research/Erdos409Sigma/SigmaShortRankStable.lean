import SigmaShortRankDescend

/-! Uniform preservation for finite independent subfamilies with arbitrary short labels. -/

namespace SigmaShortRank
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
open SigmaLinear hiding rational
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
variable {I J T B : Type} {c : ℕ → J} {b : ℕ → B} {d k m r : ℕ}
variable {z : T → U u} {x : I → U u} {S : Set (U u)}

lemma robust [Fintype T] (s : Spans (constants l) S z) : ∃ k,Robust l S k := by
  apply least
  refine ⟨Fintype.card T,fun k => ⟨Unit,plain,?_,T,inferInstance,z,le_rfl,
    s.extend (SigmaTables.plain_le l plain)⟩⟩
  exact ⟨fun _ => {()},by filter_upwards [eventually_ge_atTop 1] with n h;simpa using h,
    by simp [plain]⟩

lemma Robust.preserve [Fintype I] (e : Robust l S k) (v : ∀ i,x i∈S)
    (h : Short k u N c) (a : LinearIndependent (Tables l) x) :
    LinearIndependent (pool l c) x := by
  let y : ℕ → I → ℚ := fun i t => (x t).rep i
  have m : vector u y=x := funext fun t => mk_rep (x t)
  by_contra g
  rw [←m] at g
  exact e.descend (y:=y) (fun i => by rw [m];exact v i) h g (by rwa [m])

lemma promote (l : Tendsto N u atTop) (m : ∀ i,x i∈small (rate_top l))
    (h : LinearIndependent (constants l) x) : LinearIndependent (Tables l) x := by
  let a : I → SigmaTables.bounded l := fun i => ⟨_,m i⟩
  have g : LinearIndependent (constants l) a :=
    LinearIndependent.of_comp (SigmaTables.bounded l).val.toLinearMap h
  exact (SigmaTables.disjoint l).linearIndependent_left g

#print axioms robust
#print axioms Robust.preserve
#print axioms promote
end
end SigmaShortRank
