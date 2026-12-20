import SigmaProbesKernel
import SigmaProbesCubic
import SigmaProbesDirection

/-! The sample predicate for a step agrees with the ultrafield transition on listed vectors. -/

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

omit [Fintype I] in
lemma equation_lift (u : Ultrafilter ℕ) (o a q b r : ℕ → I → ℚ) :
    equation (lift u o) (lift u a) (lift u q) (lift u b) (lift u r)=
      lift u (fun i => equation (o i) (a i) (q i) (b i) (r i)) := by
  funext j
  simp only [lift,equation,tensor,Pi.sub_apply,Pi.add_apply,←map_add,←map_mul,←map_sub]
  rfl

lemma transfer {V : ℕ → (Cube I → ℚ) → Prop} {o a q b r : ℕ → I → ℚ}
    (v : Relations u N (tensor Z Z Z) V)
    (w : form (lift u o) Z=1) (lo : Small u N plain o)
    (la : Small u N plain a) (lq : Small u N plain q)
    (lb : Small u N plain b) (lr : Small u N plain r) :
    SigmaCorrespondence.Step (form (lift u a) Z) (form (lift u q) Z)
      (form (lift u b) Z) (form (lift u r) Z) ↔
        ∀ᶠ i in u,V i (equation (o i) (a i) (q i) (b i) (r i)) := by
  rw [←check _ _ _ _ _ w,equation_lift]
  exact v.2 _ ((lo.pair ((la.pair lq).pair (lb.pair lr))).map fun z =>
    equation z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2)

#print axioms equation_lift
#print axioms transfer
end
end SigmaProbes
