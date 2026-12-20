import SigmaReefIncome
import SigmaFerryLabel

/-! Normalize the derivation at a single new coordinate to report a nonnegative charge. -/

namespace SigmaReef
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaAccord (Chart Row Pays point factor)
open IntermediateField
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}

def Credit (l : Tendsto M u atTop) (E : IntermediateField ℚ (U u)) (z : U u) (ε : ℝ) :=
  z∈small (rate_top l) ∧ z≠0 ∧ 0≤ε ∧ ∃ D : Derivation ℚ (U u) (U u),
    (∀ t∈E,D t=0) ∧ D z=z ∧ Earns M (line E z) D ε

def Full (l : Tendsto M u atTop) (E : IntermediateField ℚ (U u)) :=
  ∃ z,Credit l E z 1

def Extra (l : Tendsto M u atTop) (E : IntermediateField ℚ (U u)) :=
  ∃ z,Credit l E z 0 ∧ Full l (E.adjoinSet {z})

lemma locate (f : z∉E.acl) :
    ∃ D : Derivation ℚ (U u) (U u),(∀ t∈E,D t=0) ∧ D z=z := by
  have t : Transcendental E z := fun h => f (mem_acl.mpr h)
  have i : AlgebraicIndependent E (fun _ : Unit => z) :=
    algebraicIndependent_unique_type_iff.mpr t
  obtain ⟨D,v⟩ := derivation_of_independent i (fun _ => z)
  exact ⟨D.restrictScalars ℚ,fun w h => D.map_algebraMap (⟨w,h⟩ : E),v ()⟩

lemma credit (l : Tendsto M u atTop) (h : Fits u w M x a c y b)
    (p : N u a*N u x∈E.acl) (j : N u c∈E.acl) (f : N u x∉E.acl)
    (r : ∀ᶠ i in u,x i≤ M i^w) (e : 0≤ε) (k : ∀ᶠ i in u,ε*rate M i≤ log (y i:ℝ)) :
    Credit l E (N u x) ε := by
  obtain ⟨D,d,n⟩ := locate f
  have t := SigmaFerry.bounded l (w₀:=w) ((h.and r).mono fun _ z => ⟨z.1.xp,z.2⟩)
  exact ⟨t,prime_nz (h.mono fun _ q => q.px),e,D,d,n,h.earns p j d n k⟩

#print axioms Credit
#print axioms Full
#print axioms Extra
#print axioms locate
#print axioms credit
end
end SigmaReef
