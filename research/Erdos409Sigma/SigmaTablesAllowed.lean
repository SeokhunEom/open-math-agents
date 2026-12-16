import SigmaTablesDivisors

/-! Both regular elements and the constant field have denominators on short tables. -/

namespace SigmaTables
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
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u} {I J R S : Type} {k m : ℕ}
variable {c : ℕ → J} {f : ℕ → R} {g : ℕ → S}

def allowed (u : Ultrafilter ℕ) (N : ℕ → ℕ) (x : U u) :=
  listed u N (fun i => (x.rep i).den)

lemma via (l : Tendsto N u atTop)
    (h : Small u N plain (fun i => (x.rep i).den)) {C : ℝ}
    (v : ∀ᶠ i in u,SigmaDenominators.cost (x.rep i) ≤ C*rate N i) : allowed u N x := by
  obtain ⟨m,hm⟩ := exists_nat_gt C
  refine ⟨h,m,?_⟩
  filter_upwards [v,l.eventually (eventually_gt_atTop 0),
    (rate_top l).eventually (eventually_ge_atTop 0)] with i e p d
  have a : log (x.rep i).den ≤ log ((N i:ℝ)^m) := by
    rw [Real.log_pow]
    exact e.trans (mul_le_mul_of_nonneg_right hm.le d)
  exact_mod_cast (Real.log_le_log_iff
    (show 0<((x.rep i).den:ℝ) by exact_mod_cast Rat.den_pos _) (by positivity)).mp a

lemma fixed (h : x∈constants l) : allowed u N x := by
  obtain ⟨b,r⟩ := mem_constants.mp h
  obtain ⟨C,e⟩ := mem_bddHeight.mp b
  exact via l ((mem_lookup.mp r).map Rat.den) (C:=C)
    (e.mono fun _ p => (cost_le _).trans p)

lemma ordinary (h : x∈regular l) : allowed u N x := by
  have d := mem_regular.mp h
  apply via l _ (d 1 zero_lt_one)
  apply low plain l
  have t : Tiny u (rate N) (fun i => SigmaDenominators.cost (x.rep i)) := d
  apply ((Tiny.const (rate_top l) (Real.log 2)).add t).mono
  filter_upwards with i
  let n := (x.rep i).den
  have p : 0 < n := Rat.den_pos _
  change log ((n+1:ℕ):ℝ) ≤ log 2+log n
  rw [←Real.log_mul (by norm_num) (by positivity)]
  apply Real.log_le_log (by positivity)
  exact_mod_cast (show n+1 ≤ 2*n by omega)

#print axioms via
#print axioms fixed
#print axioms ordinary
end
end SigmaTables
