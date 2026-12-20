import SigmaStackWidths

/-! Controlled rationals with subpower denominators have bounded logarithmic height. -/

namespace SigmaStack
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
open SigmaLinear hiding rational
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
open SigmaGenericPair (pair)
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaThreeMin (Step)
open SigmaBorder (High Scale Order)
open SigmaShortRank (pool)
variable {I J : Type} {d k m n : ℕ} {f g h : ℕ → U u} {r : ℕ → ℕ → ℚ}
variable {a q b c z w : ℕ → ℕ → ℕ}
variable {x y t : U u} {W : Submodule (constants l) (U u)}
variable {B K A Q : ℕ → ℕ}

lemma good (l : Tendsto N u atTop) (c : Tiny u (rate N) (rate K))
    (b : ∀ᶠ i in u,B i≤N i^5) (h : Fit u B K x) :
    x∈regular l ∧ x∈small (rate_top l) := by
  have d : x∈regular l := by
    refine mem_regular.mpr (c.mono (h.mono fun i hi => ?_))
    exact Real.log_le_log (by exact_mod_cast (x.rep i).den_pos) (by exact_mod_cast hi.1)
  refine ⟨d, mem_bddHeight.mpr ⟨8,?_⟩⟩
  filter_upwards [b,h,c 1 zero_lt_one,(mem_regular.mp d) 1 zero_lt_one,
    l.eventually (eventually_gt_atTop 0)] with i g v r s p
  have k : 0 < K i := (x.rep i).den_pos.trans_le v.1
  have f : (K i:ℝ)≤N i := (Real.log_le_log_iff (by positivity) (by positivity)).mp
    (by simpa only [one_mul,rate] using r)
  have w : |(x.rep i:ℝ)| ≤ (N i:ℝ)^7 := by
    calc
      _ ≤ (K i:ℝ)^2*B i := by exact_mod_cast v.2
      _ ≤ (N i:ℝ)^2*N i^5 := by gcongr;exact_mod_cast g
      _ = _ := by ring
  have a := SigmaBorder.from_exp (show (0:ℝ)≤7*rate N i from
    mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) (x:=(x.rep i:ℝ)) (by
      rw [rate,show (7:ℝ)=((7:ℕ):ℝ) by norm_num,←Real.log_pow,Real.exp_log (by positivity)]
      exact w)
  rw [SigmaExcess.split_height,SigmaExcess.den_eq,SigmaSum.size,add_max,max_le_iff]
  constructor <;> linarith only [s,a,show 0≤rate N i from Real.log_natCast_nonneg _]

#print axioms good
end
end SigmaStack
