import SigmaFourthCapScope

/-! A geometric mean of the two consecutive cofactors controls the logarithmic cost. -/

namespace SigmaFourthCap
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
open SigmaTables (exps expansion witness)
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window fee level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)
open SigmaLocalization (chart chart_mem)
open SigmaPackBox (Low Fit)

lemma SmallChain.two {N : ℕ} (s : SmallChain d e N a q) : Chain N 2 a q :=
  ⟨fun j h => s.1.1 _ (by omega),fun j h => s.1.2 _ (by omega)⟩

lemma SmallChain.cost {N : ℕ} (s : SmallChain d e N a q) :
    (a 0*q 0)^e ≤ N^(e+d)*q 1^e := by
  have m := (SigmaDense.grows s.1 (by decide : 0 < 1) (by decide)).le
  have f := Nat.mul_le_mul (s.2 0 (by decide)).1 (s.2 1 (by decide)).1
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  calc
    _ = (a 0*(a 0*q 0^2))^e := by rw [←pow_mul,mul_comm e,pow_mul];congr 1;ring
    _ ≤ (a 0*(a 1*q 1^2))^e := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ m) e
    _ = (a 0^e*a 1^e)*(q 1^e)^2 := by rw [←mul_assoc,mul_pow,mul_pow,←pow_mul,mul_comm 2, pow_mul]
    _ ≤ _ := by rw [mul_pow,sq (N^(e+d))];exact Nat.mul_le_mul_right _ f

lemma SmallChain.margin {N : ℕ} (k : d < e) (s : SmallChain d e N a q) (b : 256 ≤ N) :
    SigmaSaving.Margin 2 e N q a := by
  have g := (s.1.1 2 (by decide)).2.2.2.2.2.2.1.le
  refine ⟨SigmaSaving.chain_run (by decide) b s.two,?_⟩
  rw [Fin.prod_univ_two]
  change (a 0*q 0^2)^e*N ≤ (N*q 0*(q 1*q 2))^e
  calc
    _ = ((a 0*q 0)^e*N)*q 0^e := by rw [mul_right_comm,←mul_pow];congr 2;ring
    _ ≤ ((N^(e+d)*q 1^e)*N)*q 0^e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s.cost)
    _ = (N^(e+d+1))*(q 1^e*q 0^e) := by rw [pow_succ];ring
    _ ≤ (N^(e+e))*(q 1^e*q 0^e) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ = (N*q 0*(q 1*N))^e := by rw [pow_add,mul_pow,mul_pow,mul_pow];ring
    _ ≤ _ := by gcongr

#print axioms SmallChain.two
#print axioms SmallChain.cost
#print axioms SmallChain.margin
end
end SigmaFourthCap
