import SigmaOrderedStrict

/-! Include all bounded scales by a finite product of nonzero coordinate factors. -/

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
variable {I : Type} {D₀ h m M B : ℕ} {q a : ℕ → ℕ}
open MvPolynomial

def plane (D₀ : ℕ) (n : ℤ) : MvPolynomial (Fin (D₀+1)) ℚ := X 0 - C (n:ℚ)

lemma plane_ne (D₀ : ℕ) (n : ℤ) : plane D₀ n ≠ 0 := by
  intro h
  have z := congrArg (eval (fun _ => (n:ℚ)+1)) h
  simp [plane] at z

theorem all_levels (D₀ m : ℕ) (p : 0 < h) :
    ∃ P : MvPolynomial (Fin (D₀+1)) ℚ, P ≠ 0 ∧ ∀ M q a,
      Low D₀ h m M q a → ∀ t : Tags D₀ m,eval (observe q a t) P = 0 := by
  obtain ⟨P,n,T,v⟩ := strict D₀ m p
  let R := Icc (-((T^5:ℕ):ℤ)) ((T^5:ℕ):ℤ)
  refine ⟨P * ∏ i ∈ R,plane D₀ i,mul_ne_zero n
    (prod_ne_zero_iff.mpr fun i _ => plane_ne D₀ i),?_⟩
  intro M q a e t
  rw [map_mul,mul_eq_zero]
  by_cases b : T < M
  · exact .inl (v M b q a e t)
  right
  have l : M^5 ≤ T^5 := Nat.pow_le_pow_left (le_of_not_gt b) _
  have g := (SigmaRank.read_le e.1 (t 0).1).trans l
  have k := (SigmaRank.read_le e.1 (t 0).2).trans l
  let z : ℤ := (readAt q a (t 0).1:ℤ) - readAt q a (t 0).2
  have j : z ∈ R := by
    apply mem_Icc.mpr
    unfold z
    omega
  rw [map_prod]
  apply Finset.prod_eq_zero j
  simp only [plane,map_sub,eval_X,eval_C,observe,z,Int.cast_sub,Int.cast_natCast,sub_self]

#print axioms plane_ne
#print axioms all_levels
end
end SigmaOrdered
