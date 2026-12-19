import SigmaTallVolume

/-! Select an independent chart in each row and pay once for the shared parameters. -/

namespace SigmaTall
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cubic slope disc nextVal vanish common simple invariant invariant_pos invariant_size
  cast_cubic cast_slope cast_cross cast_next ord_strict unit_of unit_nat fee_bound ld at_fixed next_diff
  ld_div ld_pow diff_cubic diff_disc profit ord_prod select_bound)
open Finset
variable {width : ℕ}

section
variable {I H : Type} [Fintype I] [Fintype H] {X d N₀ : ℕ}
variable {x a y b : I → ℕ} {s : H → ℕ}

def view (s : H → ℕ) (x a : I → ℕ) (c : I → Chart width) : H ⊕ I → ℚ :=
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
lemma shop (g : ∀ i,Cell width N₀ (x i) (a i) (y i) (b i)) (dvd : ∀ j,s j ∣ d) (v : FinPlace ℚ) :
    ∃ c : I → Chart width,ord v (↑(∏ i,y i):ℤ)-fee (d:ℚ) v.place ≤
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
end

section
variable {I H : Type} [Fintype I] [Fintype H] {X d N₀ : ℕ}
variable {x a y b : I → ℕ} {s : H → ℕ}

omit [Fintype H] in
lemma offers (g : ∀ i, Cell width N₀ (x i) (a i) (y i) (b i)) (dvd : ∀ j,s j∣d)
    (v : Place ℚ) : ∃ c : I → Chart width, benefit (∏ i, y i) d 1 v ≤
      log (v.abv (weights x a c))-penalty v (view s x a c) := by
  let w := ∏ i, y i
  cases v with
  | inf v =>
    refine ⟨fun _ => .base,?_⟩
    have z : weights (w:=width) x a (fun _ => .base)=1 := by simp [weights,volume,factor]
    unfold benefit
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),
      ← Int.cast_natCast (R:=ℚ) w,inf_log,Int.cast_natCast,sub_self,zero_add,z]
    exact sub_le_sub_left (le_trans (penalty_le ..) (fee_nn ..)) _
  | fin v =>
    unfold benefit
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h)),
      zero_sub,map_one,Real.log_one,add_zero,←Int.cast_natCast (R:=ℚ) w]
    exact shop g dvd v

lemma lower (g : ∀ i, Cell width N₀ (x i) (a i) (y i) (b i)) (sp : ∀ j,0 < s j) (L : ℝ)
    (h : ∀ sel : Place ℚ → I → Chart width, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (weights x a (sel v))) - penalty v (view s x a (sel v))) ≤ L) :
    profit (∏ j,s j) y ≤ L := by
  apply select_bound (view (width:=width) s x a) (weights x a) _ (prod_pos fun j _ => sp j)
    (offers g (fun j => dvd_prod_of_mem _ (mem_univ j))) L h
  intro c j
  cases j with
  | inl j => exact (show (s j:ℚ)≠0 by exact_mod_cast (sp j).ne')
  | inr i => exact (g i).point_ne (c i)
end

#print axioms shop
#print axioms lower
end
end SigmaTall
