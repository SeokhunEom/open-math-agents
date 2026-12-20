import SigmaDuetCritical

/-! Natural representatives for both exceptional tests and a uniform height estimate. -/

namespace SigmaDuet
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
variable {w x a y b c N M r s t u v k j m n : ℕ}
open SigmaCargo (G)

def A (z : Bool) (x a : ℕ) := (cut z (x:ℤ) (a:ℤ)).toNat
def B (z : Bool) (x a : ℕ) := (grad z (x:ℤ) (a:ℤ)).toNat
def I (z : Bool) (c u : ℕ) := (disc z (c:ℤ) (u:ℤ)).toNat

lemma measures (p : 0< x) (t : x< a) (z : Bool) :
    (A z x a:ℤ)=cut z (x:ℤ) (a:ℤ) ∧ (B z x a:ℤ)=grad z (x:ℤ) (a:ℤ) ∧
    0< A z x a ∧ 0< B z x a ∧ A z x a≤6*(x*a) := by
  have u : (x:ℤ)< a := by exact_mod_cast t
  have r : (0:ℤ)< x := by exact_mod_cast p
  have g : x≤ x*a := Nat.le_mul_of_pos_right _ (p.trans t)
  have l : a≤ x*a := Nat.le_mul_of_pos_left _ p
  have s : (x:ℤ)≤ (x:ℤ)*a := by exact_mod_cast g
  have k : (a:ℤ)≤ (x:ℤ)*a := by exact_mod_cast l
  have y : 0< cut z (x:ℤ) (a:ℤ) ∧ 0< grad z (x:ℤ) (a:ℤ) ∧
      cut z (x:ℤ) (a:ℤ) ≤ 6*((x:ℤ)*a) := by
    cases z <;> simp only [cut,grad,hinge,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have h : (A z x a:ℤ)=cut z (x:ℤ) (a:ℤ) := Int.toNat_of_nonneg y.1.le
  have e : (B z x a:ℤ)=grad z (x:ℤ) (a:ℤ) := Int.toNat_of_nonneg y.2.1.le
  rw [←h,←e] at y
  exact ⟨h,e,by exact_mod_cast y⟩

lemma invariant (p : 0< c) (h : 256≤ u) (z : Bool) :
    (I z c u:ℤ)=disc z (c:ℤ) (u:ℤ) ∧ 0< I z c u ∧ I z c u≤9*(c*u^2)^2 := by
  obtain ⟨l,r⟩ := bound (by exact_mod_cast (show 1≤ c from p) : (1:ℤ)≤ c) (by exact_mod_cast h : (256:ℤ)≤ u) z
  have e : (I z c u:ℤ)=disc z (c:ℤ) (u:ℤ) := Int.toNat_of_nonneg l.le
  rw [←e] at l r
  exact ⟨e,by exact_mod_cast l,by exact_mod_cast r⟩

#print axioms measures
#print axioms invariant
end
end SigmaDuet
