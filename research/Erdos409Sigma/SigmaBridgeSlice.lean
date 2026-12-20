import SigmaBridgeBound

/-! Hold the shared block and the fourth-power bases fixed in the congruence. -/

namespace SigmaBridge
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
open SigmaSaving (Axis join rat multipliers balance shared large_unit swap_root profit columns
  root_dual prime_dual front blocks slopes_det diag roots)
open SigmaTall (Chart point factor Cell)
open SigmaUltralog (Z N)
variable {A I K : Type} [Field K] [CharZero K] [Fintype A] [Fintype I]
variable {s : A → K} {X g z q a : I → K} {Q : K}
variable {d : Axis A I I → Derivation ℚ K K}
open SigmaSaving (initial_dual shared_fixed shared_inclusion)
variable {B C : K} {P : I → K}

structure Slice (s : A → K) (X z q : I → K) (Q C : K) (P : I → K) : Prop where
  ne : Q≠0
  modulus : Q∈Hull s
  slope : C∈Hull s
  offset : ∀ i,P i∈Hull s
  eq : ∀ i,Q*z i = P i+X i+C*q i

omit [Fintype A] [Fintype I] in
lemma Slice.mem (e : Slice s X z q Q C P) (i : I) : z i∈Hull (join s X q) := by
  have f := shared_inclusion s X q
  have r := axis (join s X q)
  rw [←mul_div_cancel_left₀ (z i) e.ne,e.eq]
  exact div_mem (add_mem (add_mem (f (e.offset i)) (r (.inr (.inl i))))
    (mul_mem (f e.slope) (r (.inr (.inr i))))) (f e.modulus)

omit [Fintype A] [Fintype I] in
lemma Slice.dual (e : Slice s X z q Q C P) (h : Coordinates (join s X q) d) (i j : I) :
    d (.inr (.inl i)) (z j)=if i=j then 1/Q else 0 := by
  have u := congrArg (d (.inr (.inl i))) (e.eq j)
  simp only [Derivation.leibniz,smul_eq_mul,shared_fixed h i _ e.modulus,
    shared_fixed h i _ (e.offset j),map_add,shared_fixed h i _ e.slope,
    initial_dual h,root_dual h,mul_zero,add_zero,zero_add] at u
  by_cases l : i=j
  · simp only [l,↓reduceIte] at u ⊢
    exact (eq_div_iff e.ne).mpr (by rw [mul_comm]; exact u)
  simp only [l,↓reduceIte] at u ⊢
  exact (mul_eq_zero.mp u).resolve_left e.ne

#print axioms Slice.mem
#print axioms Slice.dual
end
end SigmaBridge
