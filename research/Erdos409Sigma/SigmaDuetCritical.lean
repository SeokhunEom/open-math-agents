import SigmaDuetCell

/-! At either critical residue there is a vanishing cut with invertible logarithmic direction. -/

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
namespace Cell
variable (h : Cell w M x a c y b)
include h

lemma simple (d : charge (x:ZMod y) (a:ZMod y) (c:ZMod y)=0) :
    ∃ z : Bool,cut z (x:ZMod y) (a:ZMod y)=0 ∧ grad z (x:ZMod y) (a:ZMod y)≠0 := by
  have : Fact y.Prime := ⟨h.py⟩
  have two : (2:ZMod y)≠0 := by
    have t : ¬ y∣2 := fun f => by
      have u := Nat.le_of_dvd (by decide : 0<2) f
      have := h.big
      omega
    simpa using mt (ZMod.natCast_eq_zero_iff ..).mp t
  by_cases f : (a:ZMod y)-(x:ZMod y)=0
  · refine ⟨false,f,?_⟩
    change (a:ZMod y)+(x:ZMod y)≠0
    have e := sub_eq_zero.mp f
    rw [e,←two_mul]
    apply mul_ne_zero two
    intro k
    have l := (ZMod.natCast_eq_zero_iff ..).mp k
    have r := (ZMod.natCast_eq_zero_iff ..).mp (e.trans k)
    exact h.py.ne_one (Nat.eq_one_of_dvd_one (by simpa only [h.xc.gcd_eq_one] using Nat.dvd_gcd l r))
  have z : (c:ZMod y)≠0 := mt (ZMod.natCast_eq_zero_iff ..).mp
    (h.py.coprime_iff_not_dvd.mp h.cop)
  exact ⟨true,(mul_eq_zero.mp d).resolve_left (mul_ne_zero z f),mul_ne_zero two f⟩

lemma exceptional (d : y ∣ (charge (x:ℤ) (a:ℤ) (c:ℤ)).natAbs) :
    ∃ z : Bool,(y:ℤ) ∣ cut z (x:ℤ) a ∧ ¬(y:ℤ) ∣ grad z (x:ℤ) a ∧
      (y:ℤ) ∣ disc z (c:ℤ) (↑(x*a):ℤ) := by
  have e : (y:ℤ) ∣ charge (x:ℤ) a c := Int.natAbs_dvd_natAbs.mp d
  obtain ⟨z,f,g⟩ := h.simple (by
    simpa [charge,hinge] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr e)
  refine ⟨z,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_,?_,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_⟩
  · cases z <;> simpa [cut,hinge] using f
  · intro r
    apply g
    cases z <;> simpa [grad] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr r
  have b := vanishes z h.residue f
  cases z <;> simpa [disc] using b
end Cell

#print axioms Cell.simple
#print axioms Cell.exceptional
end
end SigmaDuet
