import SigmaOrbitCriterion
import SigmaLatticeAll

/-! Subpower tables remain small after branching into uniformly subpower lists. -/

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

lemma branch (a : Small u N c f) (F : ℕ → R → Finset S)
    (e : ∀ k : ℕ,0<k → ∀ᶠ n : ℕ in atTop,∀ t,(F n t).card^k ≤ n)
    (h : ∀ᶠ i in u,g i∈F (N i) (f i)) : Small u N c g := by
  intro k
  obtain ⟨A,p,d⟩ := a (k*2)
  refine ⟨fun n j => (A n j).biUnion (F n),?_,?_⟩
  · by_cases kp : k=0
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simpa only [kp,pow_zero] using (fun _ : J => hn)
    filter_upwards [p,e (k*2) (by omega)] with n hn b
    intro j
    let s := A n j
    let M := s.sup (fun t => (F n t).card)
    have mb : M^(k*2) ≤ n := by
      rcases s.eq_empty_or_nonempty with em|ne
      · simp [M,em,zero_pow (by omega : k*2 ≠ 0)]
      obtain ⟨t,_,v⟩ := exists_mem_eq_sup s ne (fun t => (F n t).card)
      unfold M
      rw [v]
      exact b t
    have ub : (s.biUnion (F n)).card ≤ s.card*M :=
      card_biUnion_le_card_mul _ _ _ (fun _ h => le_sup (f:=fun t => (F n t).card) h)
    refine (Nat.pow_le_pow_left ub k).trans ?_
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
    rw [←pow_mul,mul_pow,pow_two n]
    exact Nat.mul_le_mul (hn j) mb
  filter_upwards [d,h] with i di hi using mem_biUnion.mpr ⟨_,di,hi⟩

#print axioms branch
end
end SigmaTables
