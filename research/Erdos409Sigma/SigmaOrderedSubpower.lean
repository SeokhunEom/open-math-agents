import SigmaOrderedBucket

/-! For arbitrary fixed length, a subpower list of equations in five variables covers every selection of differences along each run. -/

namespace SigmaOrdered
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
open SigmaUltralog (Z N)
open SigmaRank (Run Tag Difference readAt)
open SigmaSaving (starts first initial input output atStep)
variable {I : Type} {h m M B : ℕ} {q a : ℕ → ℕ}
open MvPolynomial

theorem subpower (m : ℕ) (p : 0 < h) :
    ∃ d T : ℕ, ∀ M > T, ∃ V : Finset (MvPolynomial (Fin 5) ℚ),
      V.card^h ≤ M ∧ (∀ f ∈ V,f ≠ 0 ∧ f.totalDegree ≤ d) ∧
      ∀ q a, Run m M q a → ∃ f ∈ V,∀ t : Tags 4 m,eval (observe q a t) f = 0 := by
  obtain ⟨d,T,v⟩ := local_equation 4 m (show 0 < 2*h by omega)
  refine ⟨d,max T (5^h),?_⟩
  intro M w
  obtain ⟨b,_,l,g⟩ := anchors p (show 5^h ≤ M by omega)
  choose F n c e using fun i : Fin b => v M (by omega) (left b (M^5) i.val)
  refine ⟨univ.image F,?_,?_,?_⟩
  · apply le_trans _ l
    apply Nat.pow_le_pow_left
    simpa using card_image_le (f:=F) (s:=univ)
  · intro f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact ⟨n i,c i⟩
  intro q a r
  have t : 1 < initial q a := lt_of_lt_of_le (show 1 < M by have := Nat.le_self_pow p.ne' 5; omega) r.lo
  obtain ⟨i,j,k,u⟩ := g (initial q a) t r.init.cap
  exact ⟨F i, mem_image.mpr ⟨i,mem_univ i,rfl⟩,e i q a ⟨r,j,k,u.trans (by
    rw [pow_mul M 5]
    apply Nat.pow_le_pow_left
    rw [show 5 = 4+1 from rfl,pow_succ']
    exact Nat.mul_le_mul_right _ r.init.low.le)⟩⟩

#print axioms subpower
end
end SigmaOrdered
