import SigmaSparsePartition

/-! Short lists of occupied cells allow replacement by small integral equations while avoiding identically zero fibres. -/

namespace SigmaLabels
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
open SigmaStrip (Weights)
open SigmaLinear (Box Family spec value slope)
open SigmaMoving (Sizes family params budget Parameters)
open SigmaGenericPair (atPoint)
variable {u : Ultrafilter ℕ} {N x y : ℕ → ℕ}
variable {c : ℕ → Tag} {n d : ℕ}

set_option maxHeartbeats 700000 in
lemma at_scale (a : Weights n) (m : ℕ) :
    ∃ (W : ℤ → Fin n → ℤ) (V : Finset ℕ), Parameters W ∧ V.card≤n ∧
      ∀ x y,2≤ m → n*n≤ m → n≤ m → a≠0 → atPoint a (x,y)=0 → x∉V → Sizes m 2 (x,y) →
      Box (m^(budget n+42*n+1)) (W x) ∧ spec (family n) (W x)≠0 ∧
        value (family n) (W x) y=0 := by
  by_cases s : 2≤ m ∧ n*n≤ m ∧ n≤ m ∧ a≠0
  · let T := ((range (m^42+1)) ×ˢ (range (m^2+1))).filter (fun z => atPoint a z=0)
    have f : SigmaMoving.OnCurve n T :=
      SigmaGenericPair.to_curve s.2.2.2 (fun _ q => (mem_filter.mp q).2)
    have g : ∀ z∈T,Sizes m 2 z := by
      intro z p
      simpa only [Sizes,mem_product,mem_range,Nat.lt_succ_iff] using (mem_filter.mp p).1
    obtain ⟨w,b,h,t⟩ := SigmaMoving.small_form s.1 s.2.1 g (by decide) f
    obtain ⟨V,l,u⟩ := SigmaMoving.vertical b T
    refine ⟨params w,V,SigmaMoving.parameters w,l,?_⟩
    intro x y _ _ _ _ z p e
    have j : (x,y)∈T := mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le e.1),mem_range.mpr (Nat.lt_succ_of_le e.2)⟩,z⟩
    exact ⟨SigmaMoving.small_params s.1 s.2.2.1 e h,u (x,y) j p,t (x,y) j⟩
  exact ⟨params (0 : Fin n × Fin n → ℤ),∅,SigmaMoving.parameters _,by simp,
    fun _ _ w m' b k => False.elim (s ⟨w,m',b,k⟩)⟩

lemma equation (l : Tendsto N u atTop) (t : ∀ i,(c i).1=N i)
    (a : Few u N c) (v : ¬Few u N x) (g : ∀ᶠ i in u,Sizes (N i) 2 (x i,y i)) (r : On u c x y) :
    ∃ n,∃ W : Tag → ℤ → Fin n → ℤ,(∀ j,Parameters (W j)) ∧
      ∀ᶠ i in u,Box ((N i)^(budget n+42*n+1)) (W (c i) (x i)) ∧
      spec (family n) (W (c i) (x i))≠0 ∧ value (family n) (W (c i) (x i)) (y i)=0 := by
  obtain ⟨n,b,z⟩ := r
  choose W V s m e using fun j => at_scale (b j) j.1
  have u' : ∀ᶠ i in u,x i ∉ V (c i) := Ultrafilter.eventually_not.mpr fun d => v (a.choose d m)
  refine ⟨n,W,s,?_⟩
  filter_upwards [z,u',g,l.eventually (eventually_ge_atTop (2+n*n+n))] with i h f k j
  have y' := e (c i) (x i) (y i)
  rw [t i] at y'
  exact y' (by omega) (by omega) (by omega) h.1 h.2 f k

#print axioms at_scale
#print axioms equation
end
end SigmaLabels
