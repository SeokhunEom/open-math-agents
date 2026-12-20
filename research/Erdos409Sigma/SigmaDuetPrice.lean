import SigmaDuetNonzero

/-! The square divisor contributes a full prime, including at both critical residues. -/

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
open SigmaCargo (Chart)

variable {P : FinPlace ℚ}
namespace Cell
variable (h0 : Cell w N x a c y b)
include h0

lemma regular (pos : 0< ord P (y:ℤ)) (d : ¬ y∣(charge (x:ℤ) (a:ℤ) (c:ℤ)).natAbs) :
    ord P (y:ℤ)+fee (point (x:ℚ) a c (Chart.next (w:=w))) P.place ≤ log (P.abv (factor (x:ℚ) a c (Chart.next (w:=w)))) := by
  have u := unit_of pos (price_pos h0.xa h0.cp).ne' (Int.isCoprime_iff_nat_coprime.mpr
    (h0.py.coprime_iff_not_dvd.mpr d))
  have by0 : (b:ℤ)≠0 := by exact_mod_cast h0.bp.ne'
  have yy0 : (y:ℤ)≠0 := by exact_mod_cast h0.yp.ne'
  have limit : step P.place≤ ord P y := by
    apply ord.nonunit P yy0
    intro h
    rw [ord,h,Real.log_one,neg_zero] at pos
    exact lt_irrefl _ pos
  have p := P.abv.pos (show ((b*y^2:ℕ):ℚ)≠0 by exact_mod_cast (Nat.mul_pos h0.bp
    (pow_pos h0.yp 2)).ne')
  have z := ord.sq P by0 yy0
  rw [factor,h0.next,cast_charge,map_div₀,map_neg_eq_map,u,Real.log_div one_ne_zero p.ne',
    Real.log_one,zero_sub,←Int.cast_natCast (R:=ℚ) (b*y^2)]
  change _ ≤ ord P ((b*y^2:ℕ):ℤ)
  rw [Nat.cast_mul,Nat.cast_pow,z]
  linarith [fee_bound (point (x:ℚ) a c (Chart.next (w:=w))) P.place,ord.nonneg P (b:ℤ)]
end Cell

def Pays (P : FinPlace ℚ) (x a c y : ℕ) (i : Chart w) :=
  ord P (y:ℤ)+fee (point (x:ℚ) a c i) P.place ≤ log (P.abv (factor (x:ℚ) a c i))

namespace Cell
variable (h0 : Cell w N x a c y b)
include h0

lemma special (pos : 0< ord P (y:ℤ)) (d : y∣(charge (x:ℤ) (a:ℤ) (c:ℤ)).natAbs) :
    ∃ i : Chart w, Pays P x a c y i := by
  obtain ⟨z,j,k,hj,hk,co,dA⟩ := h0.orders d
  have jp := hj.1
  have kp := hk.1
  let J : Fin (3*(2*w)+1) := ⟨j.val-1,by omega⟩
  let K : Fin (3*(2*w)+1) := ⟨k.val-1,by omega⟩
  have je : J.val+1=j.val := by dsimp [J];omega
  have ke : K.val+1=k.val := by dsimp [K];omega
  obtain ⟨_,_,cp,sp,_⟩ := measures h0.xp h0.xa z
  have fp : 0< k.val*B z x a := by
    have := h0.xp
    positivity
  refine ⟨.critical z J K,?_⟩
  have hv : P.place.abv (point (x:ℚ) a c (Chart.critical (w:=w) z J K))=1 := by
    rw [point,je,ke,cast_cut h0.xp h0.xa,cast_disc h0.cp h0.large]
    exact switch_val pos h0.yp cp (invariant h0.cp h0.large z).2.1 hj hk
  have gain := mark_order P co dA cp fp pos
  rw [Pays,fee_zero hv,add_zero,factor,ke,cast_cut h0.xp h0.xa,cast_grad h0.xp h0.xa,neg_mul,neg_div,map_neg_eq_map]
  simpa only [Nat.cast_mul] using gain

end Cell

#print axioms Cell.regular
#print axioms Cell.special
end
end SigmaDuet
