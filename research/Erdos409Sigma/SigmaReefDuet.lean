import SigmaDuetPrice
import SigmaQuotaZero

/-! Choose a critical chart using the two integral orders before choosing a place. -/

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
variable {w x a y b c N M r s t u v k j m n : ℕ}

open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaDuet
open SigmaCargo (Chart)

lemma duet (h0 : Cell w M x a c y b) (d : y∣(charge (x:ℤ) (a:ℤ) (c:ℤ)).natAbs) :
    ∃ i : Chart w, ∀ P : FinPlace ℚ,0< ord P (y:ℤ) → Pays P x a c y i := by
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
  refine ⟨.critical z J K,fun P pos => ?_⟩
  have hv : P.place.abv (point (x:ℚ) a c (Chart.critical (w:=w) z J K))=1 := by
    rw [point,je,ke,cast_cut h0.xp h0.xa,cast_disc h0.cp h0.large]
    exact switch_val pos h0.yp cp (invariant h0.cp h0.large z).2.1 hj hk
  have gain := mark_order P co dA cp fp pos
  rw [Pays,fee_zero hv,add_zero,factor,ke,cast_cut h0.xp h0.xa,cast_grad h0.xp h0.xa,neg_mul,neg_div,map_neg_eq_map]
  simpa only [Nat.cast_mul] using gain

#print axioms duet
end
end SigmaReef
