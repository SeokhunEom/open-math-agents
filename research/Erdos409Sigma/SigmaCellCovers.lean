import SigmaCellRelations

/-! Read the vertical lines, affine graphs and exceptions from a moving plane curve. -/

namespace SigmaCell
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaGenericPair (pair column atPoint evaluate)
variable {I J K H : Type} {B : ℕ → ℕ} {c : ℕ → J} {f : ℕ → I} {t : ℕ → K}
variable {a q r p x y : ℕ → ℕ} {d n m k : ℕ}
open Polynomial
open SigmaMoving (Sizes OnCurve Cover Covered Matches)

lemma select {A : ℕ → Finset I} (w : Small u N c A)
    (v : ∀ᶠ i in u,f i∈A i ∧ (A i).card≤n) : Small u N c f := by
  apply SigmaTables.branch w (fun _ a => if a.card≤n then a else ∅)
  · intro k _
    filter_upwards [eventually_ge_atTop (n^k)] with m p
    intro a
    apply le_trans _ p
    apply Nat.pow_le_pow_left
    split <;> simp_all
  filter_upwards [v] with i h
  simpa only [h.2,↓reduceIte] using h.1

lemma covers (w : Tendsto B atTop atTop) (l : Tendsto N u atTop)
    (b : ∀ᶠ i in u,Sizes (B (N i)) 42 (x i,y i))
    (p : ¬AlgebraicIndependent (localField l c) (pair u x y)) :
    ∃ n : ℕ,∃ V : ℕ → Finset ℕ,∃ F : ℕ → Finset ℚ[X],∃ E : ℕ → Finset (ℕ × ℕ),
      Small u N c V ∧ Small u N c F ∧ Small u N c E ∧
      ∀ᶠ i in u,(V i).card≤n ∧ (F i).card≤n ∧ (∀ P∈F i,P.natDegree<2) ∧
        (E i).card ≤ B (N i)^23 ∧ (Covered (V i) (F i) (x i,y i) ∨ (x i,y i)∈E i) := by
  obtain ⟨n,v,s,t⟩ := polynomial p
  let T := fun d (z : Fin n × Fin n → ℚ) =>
    (range ((B d)^42+1) ×ˢ range ((B d)^42+1)).filter (fun e => atPoint z e=0)
  have a : ∀ᶠ d in atTop,∀ z,z≠0 → Cover n 2 (B d) (T d z) := by
    filter_upwards [w.eventually (SigmaMoving.lines n)] with d h
    intro z nz
    apply h
    · intro j y
      simpa only [Sizes,mem_product,mem_range,Nat.lt_succ_iff] using (mem_filter.mp y).1
    exact SigmaGenericPair.to_curve nz (fun _ y => (mem_filter.mp y).2)
  choose! V F E a₁ a₂ a₃ a₄ a₅ using fun d z (h : ∀ z,z≠0 → Cover n 2 (B d) (T d z))
    (p : z≠0) => h z p
  have h := (table u N c (fun d _ => d)).pair s
  refine ⟨n,_,_,_,h.map (Function.uncurry V),h.map (Function.uncurry F),
    h.map (Function.uncurry E),?_⟩
  filter_upwards [l.eventually a,b,t] with i g k m
  refine ⟨a₁ _ _ g m.1,a₂ _ _ g m.1,a₃ _ _ g m.1,a₄ _ _ g m.1,a₅ _ _ g m.1 _ ?_⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le k.1),
    mem_range.mpr (Nat.lt_succ_of_le k.2)⟩,m.2⟩

#print axioms select
#print axioms covers
end
end SigmaCell
