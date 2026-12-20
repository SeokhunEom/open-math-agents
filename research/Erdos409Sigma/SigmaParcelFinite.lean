import SigmaParcelPrice

/-! Independent lower bounds for the heights can be summed before choosing any particular witnesses. -/

namespace SigmaParcel
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaLookup (rate rate_top)
open Real (log)
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {n k m j : ℕ} {ε δ C : ℝ}
variable {I : Type} {R : I → U u → Prop} {c : I → U u}

variable [Fintype I]

lemma sum_low (h : ∀ i,R i (c i)) (e : 0<ε) :
    ∀ᶠ j in u,((∑ i,price M (R i)) - Fintype.card I*ε)*rate M j ≤
      ∑ i,height ((c i).rep j) := by
  have w := eventually_all.mpr fun i => minimum (M:=M) (h i) e
  filter_upwards [w] with j t
  have a := sum_le_sum (s:=univ) fun i _ => t i
  rw [←sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at a
  exact a

def Affordable (M : ℕ → ℕ) (C : ℝ) (R : I → U u → Prop) :=
  ∀ ε : ℝ,0<ε → ∃ c : I → U u,(∀ i,R i (c i)) ∧
    ∀ᶠ j in u,(∑ i,height ((c i).rep j))≤(C+ε)*rate M j

theorem Affordable.total (l : Tendsto M u atTop) (b : Affordable M C R) :
    ∑ i,price M (R i)≤ C := by
  by_contra! h
  let d : ℝ := Fintype.card I
  have e : 0< d+1 := by unfold d;positivity
  let ε := ((∑ i,price M (R i))-C)/(2*(d+1))
  have p : 0<ε := div_pos (by linarith only [h]) (by positivity)
  obtain ⟨c,a,z⟩ := b _ p
  obtain ⟨j,w,t,q⟩ := ((z.and (sum_low (M:=M) a p)).and
    ((rate_top l).eventually (eventually_gt_atTop 0)) |>.mono fun j g =>
      And.intro g.1.1 (And.intro g.1.2 g.2)).exists
  have k : (∑ i,price M (R i))-d*ε≤ C+ε := le_of_mul_le_mul_right (t.trans w) q
  have f : ε*(2*(d+1))=(∑ i,price M (R i))-C := div_mul_cancel₀ _ (by positivity)
  linarith only [k,f,h]

#print axioms sum_low
#print axioms Affordable
#print axioms Affordable.total
end
end SigmaParcel
