import SigmaBankFinite

/-! A finite collection of small probes controls the whole bounded part of the span. -/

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
abbrev Endom (l : Tendsto N u atTop) := U u →ₗ[constants l] U u
abbrev inSpan (l : Tendsto N u atTop) (Z : I → U u) (x : U u) :=
  x∈Submodule.span (constants l) (Set.range Z)

lemma tests [Fintype I] (l : Tendsto N u atTop) (Z : I → U u)
    (h : k≠0) (b : ∀ᶠ i in u,B i≤N i^5) :
    ∃ m,∃ z : Fin m → U u,(∀ j,inSpan l Z (z j) ∧ Low u B (z j)) ∧
      ∀ f : Endom l,(∀ i,Low u B (f (Z i))) → (∀ i,Low u B (f (z i))) →
        ∀ x,inSpan l Z x → Low u B x → Fit u B (width k N) (f x) := by
  obtain ⟨d,_,r⟩ := SigmaPackBox.limited l h b I
  by_contra! no
  have grow (n : ℕ) : ∃ z : Fin n → U u,∃ f : Fin n → Endom l,
      (∀ j,inSpan l Z (z j) ∧ Low u B (z j)) ∧
      (∀ j i,Low u B (f i (Z j))) ∧
      (∀ j i,i < j → Low u B (f i (z j))) ∧
      ∀ j,¬Fit u B (width k N) (f j (z j)) := by
    induction n with
    | zero => exact ⟨Fin.elim0,Fin.elim0,by simp⟩
    | succ n ih =>
      obtain ⟨z,f,a,b,c,e⟩ := ih
      obtain ⟨g,t,v,x,q,s,y⟩ := no n z a
      refine ⟨Fin.cons x z,Fin.cons g f,?_,?_,?_,?_⟩
      · exact Fin.forall_fin_succ.mpr ⟨by simpa using And.intro q s,by simpa using a⟩
      · intro j i
        cases i using Fin.cases with
        | zero => exact t j
        | succ i => exact b j i
      · intro j i
        cases j using Fin.cases with
        | zero => simp
        | succ j =>
          cases i using Fin.cases with
          | zero => exact fun _ => v j
          | succ i => exact fun m => c j i (Fin.succ_lt_succ_iff.mp m)
      · intro j
        cases j using Fin.cases with
        | zero => exact y
        | succ j => exact e j
  obtain ⟨z,f,a,p,y,e⟩ := grow d
  exact r f Z z (fun i => (a i).1) p y e

#print axioms tests
end
end SigmaProbes
