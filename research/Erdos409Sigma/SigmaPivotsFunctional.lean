import SigmaPivotsContradiction

/-! Fixing the square bases makes the derivative of the cofactor a quotient of cyclotomic values by squares. -/

namespace SigmaPivots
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
open SigmaRank (nextVal)
variable {A I K : Type} [Field K] [CharZero K]
variable {s : A → K} {x y : I → K} {d : A ⊕ I → Derivation ℚ K K}
variable {a b c g q r z w : K} {L : IntermediateField ℚ K} {D : Derivation ℚ K K}

def tri (q : K) := q^2+q+1

lemma stationary (p : Coordinates (Sum.elim s x) d) (i : I) (h : q ∈ Hull s) :
    d (.inr i) q=0 := by
  apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp h)
  rintro _ ⟨j,rfl⟩
  simpa only [Sum.elim_inl,reduceCtorEq,↓reduceIte] using p.dual (.inr i) (.inl j)

lemma subfield (s : A → K) (x : I → K) : Hull s ≤ Hull (Sum.elim s x) := by
  apply hull_le
  intro j
  exact axis (Sum.elim s x) (.inl j)

lemma next_member (n : r ≠ 0) (e : b*r^2=nextVal q a)
    (p : q ∈ L) (u : r ∈ L) (h : a ∈ L) : b ∈ L := by
  rw [←mul_div_cancel_right₀ b (pow_ne_zero 2 n),e,nextVal]
  exact div_mem (add_mem (add_mem (mul_mem h (add_mem (add_mem (pow_mem p 2) p)
    (one_mem _))) (pow_mem p 2)) p) (pow_mem u 2)

lemma next_diff (n : r ≠ 0) (e : b*r^2=nextVal q a) (p : D q=0) (u : D r=0) :
    D b=D a*tri q/r^2 := by
  have l := congrArg D e
  simp only [nextVal,sq,map_add,Derivation.leibniz,smul_eq_mul,p,u,
    mul_zero,add_zero,zero_add,Derivation.map_one_eq_zero] at l
  apply (eq_div_iff (pow_ne_zero 2 n)).mpr
  unfold tri
  linear_combination l

#print axioms stationary
#print axioms subfield
#print axioms next_member
#print axioms next_diff
end
end SigmaPivots
