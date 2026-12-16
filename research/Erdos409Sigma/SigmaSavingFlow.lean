import SigmaSavingQuotient

/-! Allow several prime chains in a common order. A later prime does not move any earlier state, including the state entering its own step. -/

namespace SigmaSaving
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
variable {A I J K R : Type} [Field K] [CharZero K]
variable {s : A → K} {X z : I → K} {q a : J → K} {Q B : K} {c : R → K}
variable {d : Axis A I J → Derivation ℚ K K} {π : I → R → J}
open SigmaRank (nextVal)
variable [LinearOrder J] [Finite J]

structure Flow (X : I → K) (q a : J → K) : Prop where
  qnz : ∀ j,q j ≠ 0
  anz : ∀ j,a j ≠ 0
  prev : ∀ j,(∃ i, a j * q j^2 = X i) ∨ ∃ k < j,a j * q j^2 = nextVal (q k) (a k)

lemma Flow.mem (e : Flow X q a) (s : A → K) (j : J) :
    a j ∈ Hull (join s X q) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have g := axis (join s X q)
    have b (t : J) : q t ∈ Hull (join s X q) := g (.inr (.inr t))
    rw [← mul_div_cancel_right₀ (a j) (pow_ne_zero 2 (e.qnz j))]
    apply div_mem _ (pow_mem (b j) _)
    rcases e.prev j with ⟨i,h⟩|⟨k,r,h⟩
    · rw [h]
      exact g (.inr (.inl i))
    rw [h,nextVal]
    have u := pow_mem (b k) 2
    exact add_mem (add_mem (mul_mem (ih k r)
      (add_mem (add_mem u (b k)) (one_mem _))) u) (b k)

lemma Flow.fixed (e : Flow X q a) (h : Coordinates (join s X q) d)
    (i j : J) (l : j ≤ i) : d (.inr (.inr i)) (a j * q j^2) = 0 := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases e.prev j with ⟨t,r⟩|⟨k,r,w⟩
    · rw [r]
      simpa only [join,Sum.elim_inr,Sum.elim_inl,Sum.inr.injEq,reduceCtorEq,↓reduceIte]
        using h.dual (.inr (.inr i)) (.inr (.inl t))
    have neq : i ≠ k := (r.trans_le l).ne'
    rw [w,SigmaRank.next_diff _ (e.qnz k) (e.anz k) (ih k r (r.le.trans l))]
    simp only [SigmaRank.ld,prime_dual h,neq,↓reduceIte,zero_div,mul_zero]

#print axioms Flow.mem
#print axioms Flow.fixed
end
end SigmaSaving
