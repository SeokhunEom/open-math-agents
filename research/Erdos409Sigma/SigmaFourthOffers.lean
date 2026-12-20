import SigmaFourthStep

/-! Use both small input factors to pay for one squared output factor. -/

namespace SigmaFourth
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
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)
open SigmaTables (Broad plain coords input atIndex record)
open SigmaOrbit (boundedHeight)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u} {k m n D K : ℕ} {ε : ℝ} {B : ℕ → ℝ}
open SigmaDouble

lemma offers
    (e : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (ma : boundedHeight l (rate N) (variableAt u a))
    (mq : boundedHeight l (rate N) (variableAt u q))
    (p : ∀ᶠ i in u,0≤ B i)
    (hx : boundedHeight l (rate N) x) (hy : boundedHeight l B y)
    (bad : ¬ boundedHeight l B z) :
    ∃ ε : ℝ,0<ε ∧ ∃ k K,Rule k K ∧ profitable u N a q r x.rep y.rep z.rep ε k K := by
  obtain ⟨ε,h,d⟩ := threshold bad
  have nz : z≠0 := fun e => bad (e.symm ▸ zero_cutoff l p)
  have u₂ : 0<ε/2 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have first : 1≤(k:ℝ)*ε := ((div_lt_iff₀ h).mp hk).le
  have t (k) : ∃ K,Rule k K := SigmaSieveHash.affine_selection true (by decide) 6 k
  obtain ⟨K,g⟩ := t k
  refine ⟨ε,h,?_⟩
  by_cases v : profitable u N a q r x.rep y.rep z.rep ε k K
  · exact ⟨k,K,g,v⟩
  let j := K+3+k
  have second : 1≤(j:ℝ)*ε :=
    first.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ j by dsimp [j];omega)) h.le)
  obtain ⟨R,hR⟩ := t j
  refine ⟨j,R,hR,?_⟩
  have ua := nat_bound ma u₂ (e.mono fun _ t => t.pa)
  have uq := nat_bound mq u₂ (e.mono fun _ t => t.pq)
  unfold profitable at v ⊢
  filter_upwards [d,bounds hx h,bounds hy h,ua,uq,p,e,away nz,Ultrafilter.eventually_not.mpr v,
    l.eventually (eventually_ge_atTop 1)] with i w X Y A Q B' s z₁ v₁ n
  push Not at v₁
  obtain ⟨M,m,c⟩ := v₁
  intro T b
  have rn := log_le_nat n s.large.le
  have cost (t : ℕ) (lo : log (N i)≤ log t+ε*log (N i)) :
      SigmaDouble.loss t (a i) (q i) (r i) ≤ 2*(ε*rate N i) := by
    have o : 0≤ log (N i) := Real.log_natCast_nonneg _
    apply max_le
    · exact mul_nonneg (by norm_num) (mul_nonneg h.le o)
    unfold rate at A Q ⊢
    linarith only [A,Q,lo,rn]
  exact lt_of_not_ge fun a' => w
    (joint (Nat.zero_lt_of_lt m.pos) z₁ (m.disjoint b (by unfold j;omega))
      (cost _ (m.close first)) (cost _ (b.close second)) (m.close first) B'
      (mul_nonneg h.le (Real.log_natCast_nonneg _)) X.1 Y.1 X.2 Y.2 c a')

#print axioms offers
end
end SigmaFourth
