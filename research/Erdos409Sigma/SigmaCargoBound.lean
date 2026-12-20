import SigmaCargoDiscriminant

/-! On positive inputs the discriminant has bounded size and never vanishes at large height. -/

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

lemma bound {u v : ℤ} (hu : 0≤ u) (h : u≤ v) (hl : 256≤ v) :
    0< disc u v ∧ disc u v≤228*v^4 := by
  have hv : 1≤ v := by omega
  have hvp : 0< v := by omega
  let L := u^2-u*v+v^2
  have e : v^2≤2*L := by dsimp [L];nlinarith [sq_nonneg (u-v)]
  have lp : 0≤ L := by linarith [sq_nonneg v]
  have k : L≤ v^2 := by dsimp [L];nlinarith
  have low : v^4≤4*L^2 := by
    have t := pow_le_pow_left₀ (sq_nonneg v) e 2
    linarith
  have high : L^2≤ v^4 := by
    have t := pow_le_pow_left₀ lp k 2
    linarith
  have small : v≤ v^2 := by nlinarith
  have mid : v^2≤ v^3 := by nlinarith [mul_le_mul_of_nonneg_right small hvp.le]
  have large : 256*v^3≤ v^4 := by linarith [mul_le_mul_of_nonneg_right hl (pow_pos hvp 3).le]
  have he : u^2≤ v^2 := by gcongr
  have hq : u*v≤ v^2 := by nlinarith
  have hk : u^3≤ v^3 := by gcongr
  have hm : u^2*v≤ v^3 := by linarith [mul_le_mul_of_nonneg_right he hvp.le]
  have hn : u*v^2≤ v^3 := by linarith [mul_le_mul_of_nonneg_right h (sq_nonneg v)]
  unfold disc
  dsimp [L] at low high
  constructor
  · linarith [mul_nonneg (sq_nonneg u) hvp.le,mul_nonneg hu (sq_nonneg v),sq_nonneg u]
  · linarith [mul_nonneg hu hvp.le,pow_nonneg hu 3]

def invariant (c m : ℕ) := (disc (c:ℤ) (m:ℤ)).toNat

lemma size (h : c≤ m) (hl : 256≤ m) :
    0< invariant c m ∧ invariant c m≤228*m^4 ∧
    (invariant c m:ℤ)=disc (c:ℤ) (m:ℤ) := by
  obtain ⟨l,u⟩ := bound (Int.natCast_nonneg c) (by exact_mod_cast h : (c:ℤ)≤ m)
    (by exact_mod_cast hl)
  have z : (invariant c m:ℤ)=disc (c:ℤ) (m:ℤ) := Int.toNat_of_nonneg l.le
  rw [←z] at u l
  exact ⟨by exact_mod_cast l,by exact_mod_cast u,z⟩

#print axioms bound
#print axioms size
end
end SigmaCargo
