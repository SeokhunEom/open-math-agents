import SigmaReachEntries

/-! One positive-power testing width works at every captured early position. -/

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

def Ruling (s : Series u N) (p : ℕ → ℕ) (l : Tendsto N u atTop) (k : ℕ) :=
  ∀ b : ℕ → ℕ,Early u N b → Held s p l b → ∀ f g t : U u,
    t∈constants l → f∈space s p l → g∈space s p l →
    SigmaStack.Test (observe s.A p b) (observe s.Q p b) (box s p) (width k N) f g t → t=1

theorem Stage.uniform (st : Stage s p) (L : Tendsto N u atTop) :
    ∃ k : ℕ,Ruling s p L (k+1) := by
  by_contra e
  unfold Ruling at e
  push Not at e
  choose j a h x y t m v w q f using e
  have u₁ (i) := (h i).mem (a i)
  have u₂ (i) := ((h i).succ st (a i)).mem (a i).succ
  have u₃ (i) := (((h i).succ st (a i)).succ st (a i).succ).mem (a i).succ.succ
  have := st.finite L
  exact SigmaStack.diagonal (W:=space s p L) (B:=box s p)
    (a:=fun i => observe s.A p (j i)) (q:=fun i => observe s.Q p (j i))
    (b:=fun i => observe s.A p (j i+1)) (z:=fun i => observe s.Q p (j i+1))
    (c:=fun i => observe s.A p (j i+1+1)) (w:=fun i => observe s.Q p (j i+1+1))
    (V:=pair u (observe s.A p 0) (observe s.Q p 0))
    (fun _ => contain) (fun i => (u₁ i).1) (fun i => (u₁ i).2)
    (fun i => st.independent (a i) L) (fun i => (u₂ i).2) (fun i => (u₃ i).2)
    (fun i => st.step (a i)) (fun i => st.step (a i).succ)
    (fun i => (st.single (a i).succ.succ).mono fun _ t => t.2.2.2.2.2)
    (fun i => st.cap (a i).succ) (fun i => st.many (a i))
    ((st.boxed L Early.zero).mono fun _ t => t.2.1)
    (fun i => (st.boxed L (a i)).mono fun _ t => ⟨t.1,t.2.2.1⟩)
    (fun i => SigmaTables.plain_le L plain (m i)) v w q f

#print axioms Stage.uniform
end
end SigmaReach
