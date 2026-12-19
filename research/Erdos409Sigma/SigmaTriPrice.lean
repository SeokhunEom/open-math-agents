import SigmaRankAll

/-! Charge one product for a tuple of parameters and choose the other logarithmic charts independently. -/

namespace SigmaTri
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Finset SigmaRank
variable {I H : Type} [Fintype I] [Fintype H] {X d N₀ : ℕ}
variable {x a y b : I → ℕ} {s : H → ℕ}

def view (s : H → ℕ) (x a : I → ℕ) (c : I → Chart) : H ⊕ I → ℚ :=
  Sum.elim (fun j => (s j:ℚ)) (fun i => point (x i:ℚ) (a i:ℚ) (c i))

omit [Fintype H] in
lemma sum (v : FinPlace ℚ) (f : H ⊕ I → ℚ)
    (paid : v.abv (d:ℚ)=1 → ∀ j,v.abv (f (.inl j))=1) :
    penalty v.place f ≤ fee (d:ℚ) v.place + ∑ i, fee (f (.inr i)) v.place := by
  by_cases ok : ∀ i, v.abv (f (.inr i))=1
  · refine le_trans (baseline v f (d:=d) ?_) (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => fee_nn ..))
    rintro h (j|j)
    · exact paid h j
    exact ok j
  push Not at ok
  obtain ⟨i,hi⟩ := ok
  have one := Finset.single_le_sum (f:=fun j => fee (f (.inr j)) v.place)
    (fun j _ => fee_nn ..) (Finset.mem_univ i)
  rw [fee_eq (v:=v.place) hi] at one
  exact (penalty_le ..).trans (one.trans (le_add_of_nonneg_left (fee_nn ..)))

omit [Fintype H] in
lemma shop (g : ∀ i,Cell N₀ (x i) (a i) (y i) (b i)) (dvd : ∀ j,s j ∣ d) (v : FinPlace ℚ) :
    ∃ c,ord v (↑(∏ i,y i):ℤ)-fee (d:ℚ) v.place ≤
      log (v.abv (weights x a c))-penalty v.place (view s x a c) := by
  choose c hc using fun i => (g i).price v
  refine ⟨c,?_⟩
  have p := sum v (view s x a c) (d:=d) (fun z j => unit_dvd v (dvd j) z)
  have z := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (show
    ord v (y i)+fee (view s x a c (.inr i)) v.place ≤
      log (v.abv (factor (x i:ℚ) (a i) (c i))) from hc i)
  rw [Finset.sum_add_distrib] at z
  unfold weights volume
  rw [ord_prod v (fun i => (g i).yp),map_prod,Real.log_prod]
  · linarith only [p,z]
  intro i _
  exact (v.abv.pos ((g i).factor_ne (c i))).ne'

#print axioms sum
#print axioms shop
end
end SigmaTri
