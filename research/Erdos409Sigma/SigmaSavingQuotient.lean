import SigmaPickSubset

/-! The derivative dual to a starting value fixes all shared parameters and all transition primes. -/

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

lemma initial_dual (h : Coordinates (join s X q) d) (i j : I) :
    d (.inr (.inl i)) (X j) = if i=j then 1 else 0 := by
  simpa only [join,Sum.elim_inr,Sum.elim_inl,Sum.inr.injEq,Sum.inl.injEq] using
    h.dual (.inr (.inl i)) (.inr (.inl j))

lemma shared_fixed (h : Coordinates (join s X q) d) (i : I) (y : K)
    (w : y ∈ Hull s) : d (.inr (.inl i)) y = 0 := by
  apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp w)
  rintro _ ⟨j,rfl⟩
  simpa only [join,Sum.elim_inl,reduceCtorEq,↓reduceIte] using
    h.dual (.inr (.inl i)) (.inl j)

lemma shared_inclusion (s : A → K) (X : I → K) (q : J → K) :
    Hull s ≤ Hull (join s X q) := by
  apply acl_mono
  apply adjoin.mono
  rintro _ ⟨i,rfl⟩
  exact ⟨.inl i,rfl⟩

structure Quotients [Fintype R] (s : A → K) (Q B : K) (c : R → K)
    (X z : I → K) (q : J → K) (π : I → R → J) : Prop where
  ne : Q ≠ 0
  modulus : Q ∈ Hull s
  constant : B ∈ Hull s
  weights : ∀ j, c j ∈ Hull s
  eq : ∀ i, Q*z i = B + X i + ∑ j,c j*q (π i j)

variable [Fintype R]

lemma Quotients.mem (e : Quotients s Q B c X z q π) (i : I) :
    z i ∈ Hull (join s X q) := by
  have f := shared_inclusion s X q
  have g := axis (join s X q)
  rw [← mul_div_cancel_left₀ (z i) e.ne,e.eq]
  refine div_mem (add_mem (add_mem (f e.constant) (g (.inr (.inl i)))) ?_) (f e.modulus)
  exact sum_mem fun j _ => mul_mem (f (e.weights j)) (g (.inr (.inr (π i j))))

lemma Quotients.dual (e : Quotients s Q B c X z q π)
    (h : Coordinates (join s X q) d) (i j : I) :
    d (.inr (.inl i)) (z j) = if i=j then 1/Q else 0 := by
  have u := congrArg (d (.inr (.inl i))) (e.eq j)
  simp only [Derivation.leibniz,smul_eq_mul,shared_fixed h i _ e.modulus,
    shared_fixed h i _ e.constant,map_add,map_sum,shared_fixed h i _ (e.weights _),
    initial_dual h,root_dual h,mul_zero,add_zero,zero_add,sum_const_zero] at u
  by_cases l : i = j
  · simp only [l,↓reduceIte] at u ⊢
    exact (eq_div_iff e.ne).mpr (by rw [mul_comm]; exact u)
  simp only [l,↓reduceIte] at u ⊢
  exact (mul_eq_zero.mp u).resolve_left e.ne

#print axioms initial_dual
#print axioms shared_fixed
#print axioms shared_inclusion
#print axioms Quotients.mem
#print axioms Quotients.dual
end
end SigmaSaving
