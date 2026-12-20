import SigmaInclineHeight

/-! A genuine affine slope prime to the pivot denominator has full height. -/

namespace SigmaIncline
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
open Finset IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaVolumeModel
open SigmaTri (cl prior)
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {a q r : ℕ} {s : ℚ}

lemma numerator {z t : ℕ} {s h : ℚ} (e : s*t=h*z)
    (d : z.Coprime (t*h.den)) : z∣s.num.natAbs := by
  have l : (s.num:ℚ)*(t*(h.den:ℚ))=z*(h.num*(s.den:ℚ)) := by
    rw [←Rat.den_mul_eq_num,←Rat.den_mul_eq_num]
    linear_combination (s.den:ℚ)*h.den*e
  have j : s.num*((t:ℤ)*h.den)=z*(h.num*(s.den:ℤ)) := by exact_mod_cast l
  apply d.dvd_of_dvd_mul_right
  have r := Int.natAbs_dvd_natAbs.mpr
    (show (z:ℤ)∣s.num*((t:ℤ)*h.den) from ⟨_,j⟩)
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using r

lemma weight {s h : ℚ} (g : Split q r a) (e : s*r=h*q)
    (p : h≠0) (c : ¬q∣h.den) : log (q:ℝ) ≤ height s := by
  have t : s≠0 := left_ne_zero_of_mul (by rw [e];exact mul_ne_zero p (Nat.cast_ne_zero.mpr g.pq.pos.ne'))
  rw [←log_nat g.pq.pos.ne']
  exact log_num s g.pq.pos.ne' t (numerator e
    (((Nat.coprime_primes g.pq g.pr).mpr g.qr).mul_right (g.pq.coprime_iff_not_dvd.mpr c)))

lemma affine_rel {h s : U u} {q r : ℕ → ℕ} (e : s*N u r=h*N u q) :
    ∀ᶠ n in u,s.rep n*(r n:ℚ)=h.rep n*(q n:ℚ) := by
  have lift (m : U u) (t : ℕ → ℕ) :
      ∀ᶠ n in u,m.rep n*(t n:ℚ)=(m*N u t).rep n := by
    apply mk_eq_iff.mp
    change liftQ u (m.rep*(fun n => (t n:ℚ)))=_
    rw [map_mul]
    simp only [liftQ,mk_rep,N]
  filter_upwards [lift s r,lift h q] with n y t
  rw [y,e,t]

#print axioms numerator
#print axioms weight
#print axioms affine_rel
end
end SigmaIncline
