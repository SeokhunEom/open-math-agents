import SigmaCargoBound

/-! Both critical equations are positive with polynomial size. Their formal derivatives are positive. -/

namespace SigmaCargo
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
variable {w x a y b c N M r s t u v k j h m n : ℕ}

lemma cut_bound (hp : 256≤ x) (hc : 0< c) (ha : 0< a) (z : Bool) :
    0< cut z (x:ℤ) (c:ℤ) ∧ 0< grad z (x:ℤ) (c:ℤ) ∧
      cut z (x:ℤ) (c:ℤ)≤228*((c*(a*x^2):ℕ):ℤ)^2 := by
  let t : ℤ := x
  let G := t^2+t+1
  let m : ℤ := (c:ℤ)*(a*t^2)
  have ht : 256≤ t := by dsimp [t];exact_mod_cast hp
  have h1 : 1≤(c:ℤ) := by exact_mod_cast hc
  have h2 : 1≤(a:ℤ) := by exact_mod_cast ha
  have h3 : t≤ t^2 := by nlinarith
  have h4 : t^2≤(a:ℤ)*t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg t)]
  have h5 : (a:ℤ)*t^2≤ m := by dsimp [m];nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0≤(a:ℤ)*t^2 by positivity)]
  have h6 : m≤ m^2 := by nlinarith
  have low : t+1≤ G := by dsimp [G];linarith
  have cp : G≤(c:ℤ)*G := by nlinarith
  have hi : G≤3*m := by dsimp [G];linarith
  have cap : (c:ℤ)*G≤3*m := by
    have s : G≤3*((a:ℤ)*t^2) := by dsimp [G];linarith
    dsimp [m]
    linarith [mul_le_mul_of_nonneg_left s (Int.natCast_nonneg c)]
  have hg : 0≤ G := by linarith
  have cc : 2*(c:ℤ)*G^2≤18*m^2 := by
    linarith [mul_le_mul cap hi hg (by linarith : 0≤3*m)]
  have hh : G≤(c:ℤ)*G^2 := by nlinarith [mul_le_mul_of_nonneg_right cp hg]
  have hz : G≤(c:ℤ)*G*(2*t+1) := by nlinarith [mul_nonneg (show 0≤(c:ℤ)*G by linarith) (by linarith : 0≤ t)]
  push_cast
  cases z
  · change 0<2*(c:ℤ)*G^2-t-2 ∧ 0<4*(c:ℤ)*G*(2*t+1)-1 ∧
      2*(c:ℤ)*G^2-t-2≤228*m^2
    exact ⟨by linarith,by linarith,by linarith⟩
  · change 0< t^2+3*t+1 ∧ 0<2*t+3 ∧ t^2+3*t+1≤228*m^2
    exact ⟨by linarith,by linarith,by linarith⟩

def A (z : Bool) (x c : ℕ) := (cut z (x:ℤ) (c:ℤ)).toNat
def B (z : Bool) (x c : ℕ) := (grad z (x:ℤ) (c:ℤ)).toNat

#print axioms cut_bound
end
end SigmaCargo
