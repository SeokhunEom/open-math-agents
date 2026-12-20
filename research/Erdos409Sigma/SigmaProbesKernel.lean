import SigmaProbesMatrix

/-! One listed rational predicate detects every linear relation with listed coefficients on a finite family. -/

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

lemma vanishing {J : Type} [Fintype J] {v : ℕ → J → ℚ} :
    (∀ j,lift u v j=0) ↔ ∀ᶠ i in u,∀ j,v i j=0 := by
  simp only [lift,mk_eq_zero,eventually_all]

def Relations (u : Ultrafilter ℕ) (N : ℕ → ℕ) (Z : I → U u)
    (V : ℕ → (I → ℚ) → Prop) :=
  Small u N plain V ∧ ∀ f : ℕ → I → ℚ,Small u N plain f →
    (form (lift u f) Z=0 ↔ ∀ᶠ i in u,V i (f i))

theorem kernel (l : Tendsto N u atTop) (v : ∀ i,Z i∈small (rate_top l)) :
    ∃ V : ℕ → (I → ℚ) → Prop,Relations u N Z V := by
  obtain ⟨κ,p,a,e,b⟩ := exists_linearIndependent' (constants l) Z
  let : Fintype κ := Fintype.ofInjective p a
  let Y := Z ∘ p
  have m (i) : inSpan l Y (Z i) := by
    change Z i∈Submodule.span (constants l) (Set.range (Z ∘ p))
    rw [e]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose c w using fun i => expand (m i)
  let C := fun n i => sample (coords l (c i)) n
  have r : Small u N plain C := SigmaLookup.tuple fun i => listed (c i)
  refine ⟨fun n x => ∀ j,combine x (C n) j=0,r.map (fun s x => ∀ j,combine x s j=0),?_⟩
  intro f g
  have z : LinearIndependent (Tables l) Y := SigmaShortRank.promote l (fun j => v (p j)) b
  have y : ∀ i j,coords l (c i) j∈Tables l :=
    fun i j => SigmaTables.plain_le l plain (c i j).property
  have d := zero_iff z (combine_mem l (tables l g) y)
  have h : (fun i => coords l (c i)) = fun i => lift u (fun n => C n i) :=
    funext fun i => (lift_sample _).symm
  rw [compose,show (fun i => form (coords l (c i)) Y)=Z from funext w] at d
  rw [d,h,combine_lift,vanishing]

#print axioms vanishing
#print axioms Relations
#print axioms kernel
end
end SigmaProbes
