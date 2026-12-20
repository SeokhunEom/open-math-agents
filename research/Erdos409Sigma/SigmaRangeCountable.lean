import SigmaRangeList

/-! A single subpower horizon dominates any countable collection of such offsets. -/

namespace SigmaRange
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
open SigmaReach (Slow Stage Early roundUp dyadic listed_round bucket)
variable {R P : ℕ → ℕ} {X Y : Type}

lemma chooseTime (L : Tendsto N u atTop) {T : ℕ → ℕ → Prop}
    (h : ∀ j,∀ᶠ i in u,T i j) :
    ∃ a : ℕ → ℕ,Tendsto a u atTop ∧ ∀ᶠ i in u,T i (a i) := by
  let F := fun i => (range (N i+1)).filter (T i)
  let g := fun i => (F i).sup id
  have q (j) : ∀ᶠ i in u,j∈F i := by
    filter_upwards [L.eventually (eventually_ge_atTop j),h j] with i e d
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le e),d⟩
  refine ⟨g,tendsto_atTop.2 (fun j => (q j).mono fun _ e => le_sup (f:=id) e),?_⟩
  filter_upwards [q 0] with i b
  obtain ⟨w,e,d⟩ := exists_mem_eq_sup (F i) ⟨0,b⟩ id
  change T i ((F i).sup id)
  rw [d]
  exact (mem_filter.mp e).2

lemma dominate (L : Tendsto N u atTop) {r : ℕ → ℕ → ℕ} (g : ∀ j,Dash u N (r j)) :
    ∃ a : ℕ → ℕ,Dash u N a ∧ ∀ j,∀ᶠ i in u,r j i ≤ a i := by
  let T := fun i k => ∀ j∈range (k+1),∀ d∈range (k+1), r j i^d ≤ N i
  have e (k) : ∀ᶠ i in u,T i k := by
    unfold T
    rw [eventually_all_finset]
    intro j _
    rw [eventually_all_finset]
    exact fun d _ => g j d
  obtain ⟨f,t,h⟩ := chooseTime L e
  let a := fun i => (range (f i+1)).sup fun j => r j i
  refine ⟨a,?_,fun j => (t.eventually (eventually_ge_atTop j)).mono fun _ d =>
    le_sup (f:=fun j => r j _) (mem_range.mpr (Nat.lt_succ_of_le d))⟩
  intro d
  filter_upwards [t.eventually (eventually_ge_atTop d),h] with i y k
  obtain ⟨j,m,z⟩ := exists_mem_eq_sup (range (f i+1)) (nonempty_range_iff.mpr (by omega))
    (fun j => r j i)
  unfold a
  rw [z]
  exact k j m d (mem_range.mpr (Nat.lt_succ_of_le y))

#print axioms chooseTime
#print axioms dominate
end
end SigmaRange
