import SigmaBridgeBound

/-! Differentiate the first transition in the two remaining directions. -/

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
variable {A I K : Type} [Field K] [CharZero K]
variable {s : A → K} {X g z q a : I → K} {Q : K}
variable {d : Axis A I I → Derivation ℚ K K}
open SigmaSaving (initial_dual shared_fixed shared_inclusion)
variable {B C : K} {P : I → K}

structure Link (s : A → K) (X g q a : I → K) : Prop where
  weight : ∀ i,g i∈Hull s
  ne : ∀ i,q i≠0
  eq : ∀ i,a i*q i^2+1=(X i+1)*g i

variable (e : Link s X g q a)
include e
lemma Link.mem (i : I) : a i∈Hull (join s X q) := by
  have h := axis (join s X q)
  have z := eq_sub_of_add_eq (e.eq i)
  rw [(eq_div_iff (pow_ne_zero 2 (e.ne i))).mpr z]
  exact div_mem (sub_mem (mul_mem (add_mem (h (.inr (.inl i))) (one_mem _))
    (shared_inclusion s X q (e.weight i))) (one_mem _)) (pow_mem (h (.inr (.inr i))) _)

variable (h : Coordinates (join s X q) d)
include h
lemma Link.zero (i j : I) : d (.inr (.inr i)) (a j*q j^2)=0 := by
  have z : d (.inr (.inr i)) (g j)=0 := by
    apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp (e.weight j))
    rintro _ ⟨k,rfl⟩
    simpa [SigmaSaving.join] using h.dual (.inr (.inr i)) (.inl k)
  have w : d (.inr (.inr i)) (X j)=0 := by
    simpa [SigmaSaving.join] using h.dual (.inr (.inr i)) (.inr (.inl j))
  rw [eq_sub_of_add_eq (e.eq j),map_sub,Derivation.leibniz,map_add,
    Derivation.map_one_eq_zero,w,z]
  simp

lemma Link.slope (i j : I) :
    d (.inr (.inl i)) (a j*q j^2)=if i=j then g j else 0 := by
  rw [eq_sub_of_add_eq (e.eq j),map_sub,Derivation.leibniz,map_add,
    Derivation.map_one_eq_zero,initial_dual h,shared_fixed h i _ (e.weight j)]
  split <;> simp

#print axioms Link.mem
#print axioms Link.zero
#print axioms Link.slope
end
end SigmaBridge
