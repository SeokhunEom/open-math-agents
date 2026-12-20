import SigmaStackInequality

/-! At a controlled step the outgoing second coordinate has size at least N to the power one minus o(1). -/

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

lemma high (l : Tendsto N u atTop) (c : Tiny u (rate N) (rate K))
    (b : ∀ᶠ i in u,0<B i ∧ B i*N i^2 ≤ 4*(A i*Q i^2)) (a : ∀ᶠ i in u,0<A i)
    (n : t≠0) (h : Fit u B K x)
    (g : SigmaCorrespondence.Step (variableAt u A/t^2) (t*variableAt u Q) x y) :
    High u N 1 y := by
  intro β w
  have e := mk_ne_zero.mp (show liftQ u t.rep≠0 by rwa [mk_rep])
  have d := (Tiny.const (rate_top l) (log 4)).add c
  filter_upwards [b,a,e,h,SigmaClean.step g,d (1-β) (sub_pos.mpr w),
    l.eventually (eventually_ge_atTop 4)] with i j a₁ n₁ h₁ g₁ z m
  have k : (N i:ℝ) ≤ 4*K i*|(y.rep i:ℝ)| := by
    exact_mod_cast forced j.1 j.2 m h₁.2 (SigmaClean.lower a₁ n₁ g₁)
  have p : (0:ℝ)<N i := by exact_mod_cast (show 0<N i by omega)
  have v := Real.log_le_log p k
  have r : (K i:ℝ)≠0 := by
    exact_mod_cast ((x.rep i).den_pos.trans_le h₁.1).ne'
  have s : |(y.rep i:ℝ)|≠0 := by intro f;rw [f,mul_zero] at k;exact p.not_ge k
  rw [Real.log_mul (by positivity) s,Real.log_mul (by norm_num) r,Real.log_abs] at v
  simp only [rate] at z ⊢
  linarith only [v,z]

#print axioms high
end
end SigmaStack
