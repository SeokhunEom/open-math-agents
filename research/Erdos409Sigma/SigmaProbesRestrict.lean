import SigmaProbesWitness

/-! A bounded value given by listed coefficients lies in the span over the bounded-height field. -/

namespace SigmaProbes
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


variable [Fintype I] {f : ℕ → I → ℚ}

omit [Fintype I] in
lemma tables (l : Tendsto N u atTop) (c : Small u N plain f) (j : I) :
    lift u f j ∈ Tables l := read_mk.mpr (c.map fun a => a j)

lemma upper (l : Tendsto N u atTop) (c : Small u N plain f) :
    form (lift u f) Z∈Submodule.span (Tables l) (Set.range Z) :=
  (Submodule.mem_span_range_iff_exists_fun (Tables l)).mpr
    ⟨fun j => ⟨_,tables l c j⟩,rfl⟩

lemma restrict (m : LinearIndependent (constants l) Z)
    (s : ∀ j,Z j∈small (rate_top l))
    (c : Small u N plain f) (a : form (lift u f) Z∈small (rate_top l)) :
    inSpan l Z (form (lift u f) Z) := by
  by_contra t
  let Y : Option I → U u
    | none => form (lift u f) Z
    | some i => Z i
  have d : LinearIndependent (constants l) Y :=
    linearIndependent_option.mpr ⟨m,t⟩
  have b : ∀ j,Y j∈small (rate_top l) := by
    rintro (_|j)
    · exact a
    exact s j
  have E := linearIndependent_option.mp (SigmaShortRank.promote l b d)
  exact E.2 (upper l c)

lemma determined (m : LinearIndependent (Tables l) Z) {x y : I → U u}
    (a : ∀ j,x j∈Tables l) (b : ∀ j,y j∈Tables l)
    (e : form x Z=form y Z) : x=y := by
  let f : I → Tables l := fun j => ⟨x j-y j,sub_mem (a j) (b j)⟩
  have h : ∑ j,f j • Z j=0 := by
    change ∑ j,(x j-y j)*Z j=0
    simp only [sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr e
  funext j
  apply sub_eq_zero.mp
  exact congrArg Subtype.val (Fintype.linearIndependent_iff.mp m f h j)

#print axioms tables
#print axioms upper
#print axioms restrict
#print axioms determined
end
end SigmaProbes
