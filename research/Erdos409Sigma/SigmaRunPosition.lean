import SigmaRunSample

/-! A sample from a large set of starts is generic at every prescribed position with enough transitions remaining. -/

namespace SigmaLong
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
open SigmaDense (level AtLevel)
open SigmaTurning (Run)
open SigmaShift (Free)
open SigmaFibres (ProperAt)
variable {u : Ultrafilter ℕ} {N H : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}
variable {T : ℕ → Finset ℕ} {d k m t j : ℕ}

abbrev threshold := 2*limit

def obs (Q : ℕ → ℕ → ℕ) (j i : ℕ) := Q (level i) (i.unpair.2+j)

lemma gain (h : 0<d) (w : t^d ≤ m^(d-1)) (p : k^((d+1)*d)< m) :
    (k*t)^(d+1)< m^d := by
  by_contra! z
  have v := Nat.pow_le_pow_left z d
  rw [←pow_mul,←pow_mul,mul_pow,mul_comm (d+1),pow_mul t,mul_comm d (d+1)] at v
  have y := v.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _))
  have r : 0< m := Nat.zero_lt_of_lt p
  have a : (d-1)*(d+1)+1=d*d := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [Nat.succ_sub_one]
    simp only [Nat.succ_eq_add_one]
    ring
  rw [←pow_mul] at y
  have c := y.trans_lt (Nat.mul_lt_mul_of_pos_right p (by positivity))
  rw [←pow_succ',a] at c
  exact (lt_irrefl _) c

set_option exponentiation.threshold 200641 in
lemma outside (s : SigmaDense.support T∈u) (g : Full threshold u level)
    (w : ∀ m,∀ i∈T m,Run m (H m) (Q m) (A m)) (v : ∀ m,∀ i∈T m,i+j≤H m) :
    Outside u level (obs Q j) (obs A j) := by
  intro n D c b
  by_contra z
  have x := Ultrafilter.eventually_not.mpr z
  let V := {i | i∈SigmaDense.support T ∧ ProperAt (D (level i)) (obs Q j i) (obs A j i)}
  have e : V∈u := inter_mem s (Ultrafilter.mem_coe.mp (x.mono fun _ a => not_not.mp a))
  apply g V e
  intro k
  filter_upwards [SigmaFibres.bound n 110 (le_refl _),c,
    eventually_gt_atTop (k^((threshold+1)*threshold))] with m y l p
  intro S h
  let f := fun i : ℕ => i.unpair.2+j
  have a : (S.image f).card=S.card := by
    apply card_image_of_injOn
    intro i hi i' hi' r
    have d : i.unpair=i'.unpair :=
      Prod.ext ((h i hi).2.trans (h i' hi').2.symm) (Nat.add_right_cancel r)
    simpa using congrArg (fun z : ℕ × ℕ => Nat.pair z.1 z.2) d
  apply gain (by decide : 0<threshold) _ p
  by_cases empty : S=∅
  · rw [empty,card_empty,zero_pow (by decide : threshold≠0)]
    exact Nat.zero_le _
  obtain ⟨i,t⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have m₀ := w _ _ (h i t).1.1
  change Run (level i) (H (level i)) (Q (level i)) (A (level i)) at m₀
  rw [(h i t).2] at m₀
  rw [←a]
  refine y (D m) (by exact l) (b m) _ _ _ m₀ _ ?_
  intro i hi
  obtain ⟨i,z,rfl⟩ := mem_image.mp hi
  obtain ⟨⟨u₀,u₁⟩,rfl⟩ := h i z
  exact ⟨v _ _ u₀,Or.inl u₁⟩

theorem position (s : SigmaDense.support T∈u) (g : Full threshold u level)
    (l : Tendsto level u atTop)
    (w : ∀ m,∀ i∈T m,Run m (H m) (Q m) (A m)) (v : ∀ m,∀ i∈T m,i+j≤H m) :
    Free (Base l) (variableAt u (obs Q j)) (variableAt u (obs A j)) := by
  have e : ∀ᶠ i in u,i∈SigmaDense.support T := s
  exact free l (e.mono fun _ h => ((w _ _ h).row _ (v _ _ h)).lowQ.le)
    (e.mono fun _ h => ((w _ _ h).row _ (v _ _ h)).lowA.le) (outside s g w v)

#print axioms gain
#print axioms outside
#print axioms position
end
end SigmaLong
