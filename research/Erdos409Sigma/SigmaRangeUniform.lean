import SigmaRangeEntries

/-! A single precision rules out rescaling throughout the entire subpower range. -/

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
variable {c : Fin (d+1) → constants l}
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
open SigmaReach (afterAt observe row startAt nextAt bounds)
open SigmaRemove (Enough)

def Ruling (A Q : ℕ → ℕ → ℕ) (l : Tendsto N u atTop) (k : ℕ) :=
  ∀ b : ℕ → ℕ,Dash u N b → Held A Q l b → ∀ f g t : U u,
    t∈constants l → f∈space A Q l → g∈space A Q l →
    SigmaStack.Test (SigmaRange.get A b) (SigmaRange.get Q b) (big N A Q k) (width k N) f g t → t=1

theorem Album.uniform (st : Album u N A Q) (L : Tendsto N u atTop) :
    ∃ k : ℕ,Ruling A Q L (4*(k+1)) := by
  by_contra e
  unfold Ruling at e
  push Not at e
  choose j a h x y t m v w q f using e
  have u₁ (i) := (h i).mem (a i)
  have d (i) := (a i).succ L
  have u₂ (i) := ((h i).succ st (a i)).mem (d i)
  have u₃ (i) := (((h i).succ st (a i)).succ st (d i)).mem ((d i).succ L)
  obtain ⟨M,c,y₃⟩ := st.collect fun i => (d i).succ L
  have y₂ (i) : Slice u M A Q (j i+1) := (y₃ i).mono (.of_forall fun _ =>
    Nat.le_succ _)
  have y₁ (i) : Slice u M A Q (j i) := (y₂ i).mono (.of_forall fun _ => Nat.le_succ _)
  let W := Submodule.span (constants c.top) (rows A Q L)
  have cast {x} (e : x∈space A Q L) : x∈W := by
    unfold W
    rw [←c.fields L]
    exact e
  have : FiniteDimensional (constants c.top) W := by
    unfold W
    rw [←c.fields L]
    exact st.finite L
  have sub : ∀ x∈W,x∈ground A Q c.top := by
    unfold W ground planeAt belongs SigmaTables.Surface
    rw [←c.fields L]
    exact fun _ => contain
  exact SigmaStack.diagonal (l:=c.top) (W:=W) (B:=box M A Q)
    (a:=fun i => SigmaRange.get A (j i)) (q:=fun i => SigmaRange.get Q (j i))
    (b:=fun i => SigmaRange.get A (j i+1)) (z:=fun i => SigmaRange.get Q (j i+1))
    (c:=fun i => SigmaRange.get A (j i+1+1)) (w:=fun i => SigmaRange.get Q (j i+1+1))
    (V:=pair u (SigmaRange.get A 0) (SigmaRange.get Q 0))
    sub (fun i => cast (u₁ i).1) (fun i => cast (u₁ i).2)
    (fun i => by rw [←c.tables L];exact st.independent (a i) L)
    (fun i => cast (u₂ i).2) (fun i => cast (u₃ i).2)
    (fun i => (y₁ i).step) (fun i => (y₂ i).step)
    (fun i => (y₃ i).single.mono fun _ t => t.2.2.2.2.2)
    (fun i => (y₂ i).cap) (fun i => (y₁ i).many)
    (((y₁ 0).boxed c.top).mono fun _ t => t.2.1)
    (fun i => ((y₁ i).boxed c.top).mono fun _ t => ⟨t.1,t.2.2.1⟩)
    (fun i => by rw [←c.tables L];exact SigmaTables.plain_le L plain (m i))
    (fun i => cast (v i)) (fun i => cast (w i)) (fun i => c.test (Nat.succ_ne_zero _) (q i)) f

#print axioms Album.uniform
end
end SigmaRange
