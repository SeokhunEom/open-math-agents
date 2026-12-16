import SigmaCellQuotients

/-! Consequences of the one-variable estimate inside a common residue class. -/

namespace SigmaCell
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
open SigmaTables (localField plain_le)
open SigmaGenericPair (pair column atPoint evaluate)
variable {I J K H : Type} {B : ℕ → ℕ} {c : ℕ → J} {f : ℕ → I} {t : ℕ → K}
variable {a q r p x y : ℕ → ℕ} {d n m k : ℕ}

lemma twice (h : Scale u N B c p) (v : Framed u N B c p x) (z : Framed u N B c p y)
    (r : Rich u N B c x) (D : Tangent l c) (a : D (variableAt u x)=1)
    (s : ∀ E : Tangent l c,E (variableAt u x)=0 → E (variableAt u y)=0) :
    D (D (variableAt u y))=0 := by
  have n : variableAt u p≠0 := mk_ne_zero.mpr (h.pos.mono fun _ g => Nat.cast_ne_zero.mpr g.ne')
  have b : D (variableAt u p)=0 :=
    D.map_algebraMap ⟨variableAt u p,(read_nat l).mpr h.known⟩
  have e : D (D (variableAt u (quot x p)))=0 := by
    have t := congrArg D a
    rw [v.deriv h D,Derivation.leibniz,b,smul_zero,add_zero,smul_eq_mul,
      Derivation.map_one_eq_zero] at t
    exact (mul_eq_zero.mp t).resolve_left n
  rw [z.deriv h D,Derivation.leibniz,b,smul_zero,add_zero,smul_eq_mul]
  apply mul_eq_zero_of_right
  apply second h.large _ (r.quotient h v) D e
  · intro E j
    have t := s E (by rw [v.deriv h E,j,mul_zero])
    rw [z.deriv h E] at t
    exact (mul_eq_zero.mp t).resolve_left n
  exact v.size.and z.size

#print axioms twice
end
end SigmaCell
