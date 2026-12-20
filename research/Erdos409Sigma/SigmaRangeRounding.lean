import SigmaRangeSpan
import SigmaRangeDyadic

/-! A common enlarged box covers the coordinates seen at every sample-dependent short time. -/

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

lemma Close.factor (c : Close u N M) (L : Tendsto N u atTop) (p : k≠0) :
    ∀ᶠ i in u,4*N i^2≤width k N i^2*M i^2 := by
  have w := Nat.mul_ne_zero (by decide : 2≠0) p
  filter_upwards [c.slack L w,(SigmaPackBox.wide L p).eventually (eventually_ge_atTop 2)]
    with i a b
  have q : width (2*k) N i^2≤width k N i := by
    apply (Nat.le_nthRoot_iff p).mpr
    rw [←pow_mul]
    exact Nat.pow_nthRoot_le (.inl w)
  rw [show 4=2*2 by decide, mul_assoc]
  apply (Nat.mul_le_mul_left _ a).trans
  rw [←mul_assoc,sq (width k N i)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul b q)

lemma Slice.floor (v : Slice u N A Q b) :
    ∀ᶠ i in u,N i^3≤level A Q b i :=
  v.single.mono fun i h => by
    rw [show (N i)^3=N i*N i^2 by ring]
    exact Nat.mul_le_mul h.2.2.1.le (Nat.pow_le_pow_left h.2.2.2.1.le _)

lemma Album.fixed (st : Album u N A Q) :
    ∀ᶠ i in u,0<box N A Q i ∧ box N A Q i≤N i^4 ∧
      level A Q 0 i≤box N A Q i*N i^2 ∧ box N A Q i*N i^2≤4*level A Q 0 i := by
  obtain ⟨M,c,v⟩ := st.get 0 (const st.top 0)
  filter_upwards [st.top.eventually (eventually_ge_atTop 4),v.floor,c.near 2,
    st.entry (const st.top 0)] with i n a e w
  exact evaluate n (e.trans a) w.2.2

lemma Album.boxed (st : Album u N A Q) (pk : k≠0) (eb : Dash u N b) :
    ∀ᶠ i in u,SigmaRange.get A b i≤big N A Q k i ∧ SigmaRange.get Q b i≤big N A Q k i := by
  obtain ⟨M,c,v⟩ := st.get b eb
  have r := v.mono (b:=0) (.of_forall fun i => Nat.zero_le _)
  filter_upwards [v.boxed c.top,r.boxed c.top,st.fixed,c.factor st.top pk,
    c.top.eventually (eventually_gt_atTop 0)] with i x y z e a
  have f : box M A Q i ≤ big N A Q k i := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos a 2)
    apply y.2.2.1.trans
    apply (Nat.mul_le_mul_left _ z.2.2.1).trans
    unfold big
    rw [mul_left_comm,mul_assoc]
    exact Nat.mul_le_mul_left _ e
  exact ⟨x.2.2.2.1.trans f,x.2.2.2.2.trans f⟩

#print axioms Close.factor
#print axioms Slice.floor
#print axioms Album.fixed
#print axioms Album.boxed
end
end SigmaRange
