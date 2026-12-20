import SigmaProbesFinite

/-! Linear coordinates and evaluation on rational samples. -/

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


variable [Fintype I]

def form {L : Type} [CommRing L] (c z : I → L) := ∑ j,c j*z j

def lift (u : Ultrafilter ℕ) (z : ℕ → I → ℚ) := fun j => liftQ u (fun i => z i j)
def sample (Z : I → U u) (i : ℕ) := fun j => (Z j).rep i
def coords (l : Tendsto N u atTop) (c : I → constants l) :=
  fun j => (c j : U u)

lemma form_lift (z f : ℕ → I → ℚ) :
    form (lift u f) (lift u z)=liftQ u (fun i => form (f i) (z i)) := by
  unfold form lift
  simp only [←map_mul,←map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply]

omit [Fintype I] in
lemma lift_sample (Z : I → U u) : lift u (sample Z)=Z := funext fun j => mk_rep (Z j)

lemma listed (c : I → constants l) :
    Small u N plain (sample (coords l c)) :=
  SigmaLookup.tuple fun j => mem_lookup.mp (SigmaTables.mem_constants.mp (c j).property).2

lemma expand (h : inSpan l Z x) :
    ∃ c : I → constants l,form (coords l c) Z=x := by
  obtain ⟨c,m⟩ := (Submodule.mem_span_range_iff_exists_fun (constants l)).mp h
  exact ⟨c,m⟩

lemma sub (c : I → constants l) : inSpan l Z (form (coords l c) Z) :=
  (Submodule.mem_span_range_iff_exists_fun (constants l)).mpr ⟨c,rfl⟩

lemma mapping (h : LinearIndependent (constants l) Z) (Y : I → U u) :
    ∃ f : Endom l,(∀ i,f (Z i)=Y i) ∧ ∀ c : I → constants l,
      f (form (coords l c) Z) = form (coords l c) Y := by
  let s := (Module.Basis.span h).constr (constants l) Y
  obtain ⟨f,w⟩ := s.exists_extend
  have e (i : I) : f (Z i)=Y i := by
    have r := LinearMap.congr_fun w (Module.Basis.span h i)
    simp only [LinearMap.comp_apply,Submodule.subtype_apply] at r
    simpa only [Module.Basis.span_apply] using r.trans ((Module.Basis.span h).constr_basis (constants l) Y i)
  refine ⟨f,e,fun c => ?_⟩
  change f (∑ i,c i • Z i) = ∑ i,c i • Y i
  simp only [map_sum,map_smul,e]

#print axioms form_lift
#print axioms lift_sample
#print axioms listed
#print axioms expand
#print axioms sub
#print axioms mapping
end
end SigmaProbes
