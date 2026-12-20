import SigmaProbesFinite

/-! The positive-power testing width still gives bounded logarithmic height. -/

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


lemma bounded (l : Tendsto N u atTop) (c : k≠0)
    (b : ∀ᶠ i in u,B i≤N i^5) (h : Fit u B (width k N) x) :
    x∈small (rate_top l) := by
  let K := width k N
  refine mem_bddHeight.mpr ⟨8,?_⟩
  filter_upwards [b,h,l.eventually (eventually_gt_atTop 0)] with i g v p
  have e : 0 < K i := (x.rep i).den_pos.trans_le v.1
  have y : K i≤N i :=
    (Nat.le_self_pow c _).trans (Nat.pow_nthRoot_le (.inl c))
  have f : (K i:ℝ)≤N i := by exact_mod_cast y
  have s : log (x.rep i).den ≤ rate N i :=
    Real.log_le_log (by exact_mod_cast (x.rep i).den_pos)
      (by exact_mod_cast v.1.trans y)
  have w : |(x.rep i:ℝ)| ≤ (N i:ℝ)^7 := by
    calc
      _ ≤ (K i:ℝ)^2*B i := by exact_mod_cast v.2
      _ ≤ (N i:ℝ)^2*N i^5 := by gcongr;exact_mod_cast g
      _ = _ := by ring
  have a := SigmaBorder.from_exp (show (0:ℝ)≤7*rate N i from
    mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) (x:=(x.rep i:ℝ)) (by
      rw [rate,show (7:ℝ)=((7:ℕ):ℝ) by norm_num,←Real.log_pow,Real.exp_log (by positivity)]
      exact w)
  rw [SigmaExcess.split_height,SigmaExcess.den_eq,SigmaDenominators.cost,SigmaSum.size,add_max,max_le_iff]
  constructor <;> linarith only [s,a,show 0≤rate N i from Real.log_natCast_nonneg _]

lemma low_read (c : ℕ → ℚ) :
    Low u B (liftQ u c) ↔ ∀ᶠ i in u,SigmaPackBox.small (B i) (c i) := by
  apply eventually_congr
  filter_upwards [eventually_rep_mk u c] with i h
  rw [show (liftQ u c).rep i=c i from h]

lemma fit_read (c : ℕ → ℚ) :
    Fit u B K (liftQ u c) ↔ ∀ᶠ i in u,controlled (B i) (K i) (c i) := by
  apply eventually_congr
  filter_upwards [eventually_rep_mk u c] with i h
  rw [show (liftQ u c).rep i=c i from h]

#print axioms bounded
#print axioms low_read
#print axioms fit_read
end
end SigmaProbes
