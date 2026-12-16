import SigmaTablesAvoid

/-! A projection of nearly full size avoids every list with a fixed power saving. -/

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
open MvPolynomial SigmaPaint
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ}
variable {f : ℕ → H → ℕ} {p : MvPolynomial H ℚ} {V : ℕ → Finset (MvPolynomial H ℚ)}

def Broad (u : Ultrafilter ℕ) (N : ℕ → ℕ) (f : ℕ → I) :=
  ∀ (k : ℕ) (V : ℕ → Finset I),(∀ᶠ n in atTop,(V n).card^(k+1) ≤ n^k) →
    ∀ᶠ i in u,f i∉V (N i)

lemma squeeze {n k m t : ℕ} (b : t^(m+1)≤n^m) (p : k^(m+1)<n) : k*t<n := by
  have pos : 0<n := lt_of_le_of_lt (Nat.zero_le _) p
  by_contra! h
  have u := Nat.pow_le_pow_left h (m+1)
  rw [mul_pow] at u
  have w := (u.trans (Nat.mul_le_mul_left _ b)).trans_lt
    (Nat.mul_lt_mul_of_pos_right p (pow_pos pos m))
  rw [←pow_succ'] at w
  exact lt_irrefl _ w

lemma broad_of_full {x : ℕ → I} (a : Full u N)
    (p : ∃ X∈u,∀ i∈X,∀ j∈X,N i=N j → x i=x j → i=j) :
    Broad u N x := by
  obtain ⟨X,m,ne⟩ := p
  intro k V v
  let Y := {i | i∈X ∧ x i∈V (N i)}
  have y : Thin N Y := by
    intro s
    filter_upwards [v,eventually_gt_atTop (s^(k+1))] with t b c
    intro T h
    have r : T.card ≤ (V t).card := by
      apply card_le_card_of_injOn x
      · intro i hi
        exact (h i hi).2 ▸ (h i hi).1.2
      intro i hi j hj g
      exact ne i (h i hi).1.1 j (h j hj).1.1 ((h i hi).2.trans (h j hj).2.symm) g
    exact squeeze ((Nat.pow_le_pow_left r _).trans b) c
  filter_upwards [Ultrafilter.mem_coe.mpr m,Ultrafilter.mem_coe.mpr (a.excludes y)]
    with i hi hv using fun w => hv ⟨hi,w⟩

lemma Broad.map {x : ℕ → I} {y : ℕ → J} (a : Broad u N x)
    (F : J → I) (p : ∀ᶠ i in u,x i=F (y i)) : Broad u N y := by
  intro k V v
  have w := a k (fun i => (V i).image F)
    (v.mono fun _ h => (Nat.pow_le_pow_left card_image_le _).trans h)
  filter_upwards [p,w] with i hi hv using fun e => hv (hi.symm ▸ mem_image_of_mem F e)

#print axioms squeeze
#print axioms broad_of_full
#print axioms Broad.map
end
end SigmaTables
