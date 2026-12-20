import SigmaSharpComponents
import SigmaGeometricBracket

/-! A fourth power followed by a squared factor whose primes exceed the level. The cofactor of the square is unrestricted. -/

namespace SigmaFourth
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
open ArithmeticJacobian SigmaSum
open SigmaDouble (Mode row)
variable {n M a q b r w k K : ℕ} {x y z : ℚ} {v : FinPlace ℚ}
variable {F I A : Type} [Field F] [Fintype I] [Fintype A]

def geom (q : ℕ) := q^4+q^3+q^2+q+1

structure Step (n q a r b : ℕ) : Prop where
  pa : 0< a
  pq : 0< q
  pb : 0< b
  rough : ∀ M,0< M → M≤ n → M.Coprime r
  large : n< r
  base : q≤ n^2
  other : a≤ n^3
  eq : b*r^2+1=(a+1)*geom q

lemma Step.coprime (h : Step n q a r b) : r.Coprime (geom q) := by
  apply Nat.coprime_of_dvd
  intro p hp d g
  have t : p ∣ b*r^2 + 1 := h.eq.symm ▸ dvd_mul_of_dvd_right g (a+1)
  have l : p ∣ b*r^2 := dvd_mul_of_dvd_right (dvd_pow d (by decide : 2≠0)) _
  exact hp.not_dvd_one ((Nat.dvd_add_right l).mp t)

lemma Step.pos (h : Step n q a r b) : 0< r := Nat.zero_lt_of_lt h.large

lemma transition {u : Ultrafilter ℕ} {N a q r b : ℕ → ℕ}
    (h : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i)) :
    variableAt u b*variableAt u r^2+1=(variableAt u a+1)*
      (variableAt u q^4+variableAt u q^3+variableAt u q^2+variableAt u q+1) := by
  simp only [variableAt,liftQ,←map_one (Ultrafield.mk (u:=u) (F:=fun _ => ℚ)),
    ←map_mul,←map_pow,←map_add]
  apply mk_eq_mk.mpr
  filter_upwards [h] with i hi
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.one_apply]
  exact_mod_cast hi.eq

#print axioms Step.coprime
#print axioms Step.pos
#print axioms transition
end
end SigmaFourth
