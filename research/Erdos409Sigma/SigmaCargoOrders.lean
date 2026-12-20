import SigmaCargoBounds

/-! The two orders at a critical prime give a unit with a pole in its logarithmic derivative. -/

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

namespace Cell
variable (h0 : Cell w N x a c y b)
include h0

lemma orders (d : y∣(cross (x:ℤ) (a:ℤ)).natAbs) :
    ∃ (z : Bool) (j k : Fin (3*(2*w)+1)), PowerPart y (A z x c) j ∧
      PowerPart y (invariant c (c*(a*x^2))) k ∧ y.Coprime (k.val*x*B z x c) ∧ y∣A z x c := by
  obtain ⟨d2,z,d1,n⟩ := h0.exceptional d
  obtain ⟨l,r,p,_q,m⟩ := h0.cut_info z
  rw [←h0.cast,Int.natCast_dvd_natCast] at d2
  rw [←l,Int.natCast_dvd_natCast] at d1
  rw [←r,Int.natCast_dvd_natCast] at n
  obtain ⟨j,e⟩ := exists_part h0.py p d1 m
  obtain ⟨k,f⟩ := exists_part h0.py h0.inv_pos d2 h0.inv_bound
  have ck : y.Coprime k.val := by
    apply h0.py.coprime_iff_not_dvd.mpr
    intro h
    have l := Nat.le_of_dvd f.1 h
    have z := h0.room.trans_lt h0.high
    omega
  have co : y.Coprime x := by
    apply (Nat.coprime_primes h0.py h0.px).mpr
    rintro rfl
    exact h0.nx d
  exact ⟨z,j,k,e,f,(ck.mul_right co).mul_right (h0.py.coprime_iff_not_dvd.mpr n),d1⟩

lemma cast_disc : disc (c:ℚ) (c*((a:ℚ)*x^2))=(invariant c (c*(a*x^2)):ℚ) := by
  have r := congrArg (Int.cast (R:=ℚ)) h0.cast
  simpa [disc] using r.symm

lemma cast_cut (z : Bool) : cut z (x:ℚ) (c:ℚ)=(A z x c:ℚ) := by
  have r := congrArg (Int.cast (R:=ℚ)) (h0.cut_info z).1
  cases z <;> simpa [cut] using r.symm

lemma cast_grad (z : Bool) : grad z (x:ℚ) (c:ℚ)=(B z x c:ℚ) := by
  have r := congrArg (Int.cast (R:=ℚ)) (h0.cut_info z).2.1
  cases z <;> simpa [grad] using r.symm
end Cell

#print axioms Cell.orders
#print axioms Cell.cast_disc
#print axioms Cell.cast_cut
#print axioms Cell.cast_grad
end
end SigmaCargo
