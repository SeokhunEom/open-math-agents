import SigmaReachUniform

/-! Choose a basis consisting solely of the unit and observed entries. -/

namespace SigmaReach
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
open SigmaWidePath (Tables suffix)
open SigmaRecurrence (atStep Follows companion block)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure)
open SigmaCorrespondence (Linear)
open SigmaTrack3 (Track)
open SigmaTripleStep (Cap)
open SigmaGenericPair (pair)
variable {d e m n j k : ℕ} {M p b q a r : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v w : ℤ}
variable {x y : U u} {t : Track u N}
open SigmaPackBox (Low Fit width controlled)
variable {B K : ℕ → ℕ} {I J : Type} {Z : I → U u}


open SigmaProbes
open SigmaCorrespondence (Step)
open SigmaRewind (Series Middle Center)
open SigmaForecast (point state Duo Vec readAt Law InBox Tested Source Rigid Program)
open SigmaSharp (belongs)
variable {s : Series u N} {G H : ℕ → ℕ}

structure Frame (s : Series u N) (p : ℕ → ℕ) (l : Tendsto N u atTop) (Z : I → U u) : Prop where
  holds : ∀ i,Z i∈rows s p l
  li : LinearIndependent (constants l) Z
  basis : Submodule.span (constants l) (Set.range Z)=space s p l

lemma Stage.frame (st : Stage s p) (L : Tendsto N u atTop) :
    ∃ (I : Type) (_ : Fintype I) (Z : I → U u),Frame s p L Z := by
  obtain ⟨D,e,w,h⟩ := exists_linearIndependent (constants L) (rows s p L)
  have : FiniteDimensional (constants L) (space s p L) := st.finite L
  let f : D → space s p L := fun x => ⟨x.val,Submodule.subset_span (e x.property)⟩
  have li : LinearIndependent (constants L) f :=
    LinearIndependent.of_comp (space s p L).subtype h
  have := li.finite
  refine ⟨D,Fintype.ofFinite _,Subtype.val,fun i => e i.property,h,?_⟩
  rw [Subtype.range_coe]
  exact w

lemma Frame.inside (f : Frame s p l Z) (st : Stage s p)
    (eb : Early u N b) (a : Held s p l b) :
    InBox l (box s p) Z (row s p b) :=
  ⟨⟨f.basis.ge (a.mem eb).1,(st.low l eb).1⟩,⟨f.basis.ge (a.mem eb).2,(st.low l eb).2⟩⟩

#print axioms Stage.frame
#print axioms Frame.inside
end
end SigmaReach
