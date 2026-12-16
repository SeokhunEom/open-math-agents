import SigmaDoubleOffers

/-! A subpower label preserves avoidance of power-saving lists. -/

namespace SigmaDouble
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
open MvPolynomial SigmaPaint SigmaTables
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ} {c : ℕ → J}
variable {f : ℕ → H → ℕ} {V : ℕ → J → Finset (MvPolynomial H ℚ)}

lemma broad_fiber {x : ℕ → I} (a : Broad u N x) (s : Small u N plain c)
    (W : ℕ → J → Finset I) (v : ∀ᶠ n : ℕ in atTop, ∀ j,(W n j).card^(k+1) ≤ n^k) :
    ∀ᶠ i in u,x i∉W (N i) (c i) := by
  obtain ⟨A,p,e⟩ := s ((k+1)*2)
  let T := fun n => (A n ()).biUnion (W n)
  have h : ∀ᶠ n : ℕ in atTop,(T n).card^(k*2+1+1) ≤ n^(k*2+1) := by
    filter_upwards [p,v] with n b z
    let S := A n ()
    let M := S.sup (fun j => (W n j).card)
    have g : M^(k+1) ≤ n^k := by
      rcases S.eq_empty_or_nonempty with r|r
      · simp [M,r]
      obtain ⟨j,_,y⟩ := exists_mem_eq_sup S r (fun j => (W n j).card)
      unfold M
      rw [y]
      exact z j
    have t : (T n).card ≤ S.card*M :=
      card_biUnion_le_card_mul _ _ _ (fun _ h => le_sup (f:=fun j => (W n j).card) h)
    rw [show k*2+1+1 = (k+1)*2 by omega,pow_succ' n]
    refine (Nat.pow_le_pow_left t _).trans ?_
    rw [mul_pow,pow_mul M,pow_mul n]
    exact Nat.mul_le_mul (b ()) (Nat.pow_le_pow_left g _)
  filter_upwards [e,a _ T h] with i hi t using fun r => t (mem_biUnion.mpr ⟨_,hi,r⟩)

#print axioms broad_fiber
end
end SigmaDouble
