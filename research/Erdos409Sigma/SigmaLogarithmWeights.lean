import SigmaRecoverCurves

/-! Group powers of an exponential and an additive coordinate by generalized eigenspaces. -/

namespace SigmaLogarithm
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
open Module.End SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K] {d : Derivation F K K}
variable {x y : K}

lemma eigen_part {p : F} (a : d x=p • x) : x∈part d p := by
  rw [part,mem_maxGenEigenspace]
  exact ⟨1,by rw [pow_one];exact sub_eq_zero.mpr a⟩

lemma slice_part (b : d y=1) : y∈part d 0 := by
  rw [part,mem_maxGenEigenspace]
  refine ⟨2,?_⟩
  change (shift d 0^2) y=0
  simp only [pow_two,Module.End.mul_apply,apply_shift,b,zero_smul,sub_zero,
    Derivation.map_one_eq_zero]

variable [CharZero F]

lemma powers {p : F} (s : x∈part d p) (n : ℕ) : x^n∈part d (n*p) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact eigen_part (by rw [zero_smul,Derivation.map_one_eq_zero])
  | succ n h =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact pair_mem h s

lemma factor (a : d x=x) (b : d y=1) (i j : ℕ) : x^i*y^j∈part d (i:F) := by
  have h : x∈part d 1 := eigen_part (by rw [one_smul,a])
  simpa only [mul_one,mul_zero,add_zero] using pair_mem (powers h i) (powers (slice_part b) j)

#print axioms eigen_part
#print axioms slice_part
#print axioms powers
#print axioms factor
end
end SigmaLogarithm
