import SigmaCargoCutSize

/-! Critical and ordinary cases of one marked transition, allowing equality of the two repeated primes across the step. -/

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

structure Cell (w N x a c y b : ℕ) : Prop where
  room : 3*(2*w)+1 ≤ N
  level : 256≤ N
  px : x.Prime
  pa : a.Prime
  py : y.Prime
  bp : 0< b
  ne : x≠a
  low : N< x
  high : N< y
  cp : 0< c
  cap : c*(a*x^2)≤ N^w
  eq : b*y^2+1=c*(a+1)*(x^2+x+1)

namespace Cell
variable (h0 : Cell w N x a c y b)
include h0

lemma big : 256< y := h0.level.trans_lt h0.high
lemma xbig : 256< x := h0.level.trans_lt h0.low
lemma xp : 0< x := h0.px.pos
lemma ap : 0< a := h0.pa.pos
lemma yp : 0< y := h0.py.pos

lemma next : out (x:ℚ) a c=(↑(b*y^2):ℚ) := by
  have z := congrArg (Nat.cast (R:=ℚ)) h0.eq
  push_cast at z ⊢
  unfold out
  linear_combination -z

lemma xc : x.Coprime a := (Nat.coprime_primes h0.px h0.pa).mpr h0.ne


lemma nx : ¬x∣(cross (x:ℤ) (a:ℤ)).natAbs := by
  intro hx
  have g : (x:ℤ)∣cross (x:ℤ) (a:ℤ) := Int.natAbs_dvd_natAbs.mp hx
  obtain ⟨t,e⟩ := g
  have z : x∣2*a := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨2*x+1-a-t,?_⟩
    unfold cross at e
    push_cast
    linear_combination -e
  have p := h0.xc.dvd_of_dvd_mul_right z
  have u := Nat.le_of_dvd (by decide : 0<2) p
  have := h0.xbig
  omega

lemma nz : cross (x:ℤ) (a:ℤ)≠0 := by
  intro e
  apply h0.nx
  rw [e]
  exact dvd_zero _

lemma yunit (l : 0< m) (s : m≤256) : (m:ZMod y)≠0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro d
  exact (not_lt_of_ge (Nat.le_of_dvd l d)) (s.trans_lt h0.big)

lemma residue : out (x:ZMod y) (a:ZMod y) (c:ZMod y)=0 := by
  have r := congrArg (Nat.cast (R:=ZMod y)) h0.eq
  simp at r
  unfold out
  exact sub_eq_zero.mpr r.symm

lemma cop : y.Coprime c := by
  apply h0.py.coprime_iff_not_dvd.mpr
  intro d
  have e := h0.residue
  have f := (ZMod.natCast_eq_zero_iff ..).mpr d
  have : Fact y.Prime := ⟨h0.py⟩
  simp [out,f] at e

lemma exceptional (d : y∣(cross (x:ℤ) (a:ℤ)).natAbs) :
    (↑y:ℤ)∣disc (c:ℤ) (↑(c*(a*x^2)):ℤ) ∧
    ∃ z : Bool, (↑y:ℤ)∣cut z (x:ℤ) (c:ℤ) ∧ ¬(↑y:ℤ)∣grad z (x:ℤ) (c:ℤ) := by
  have : Fact y.Prime := ⟨h0.py⟩
  have h : cross (x:ZMod y) (a:ZMod y)=0 := by
    have f : (↑y:ℤ)∣cross (x:ℤ) (a:ℤ) := Int.natAbs_dvd_natAbs.mp d
    simpa [cross] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr f
  have z := common h0.residue h (by simpa using h0.yunit (m:=2) (by decide) (by decide))
  obtain ⟨i,d1,d2⟩ := simple h0.residue h
    (by simpa using h0.yunit (m:=3) (by decide) (by decide))
    (by simpa using h0.yunit (m:=5) (by decide) (by decide))
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_,i,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_,?_⟩
  · simpa [disc] using z
  · cases i <;> simpa [cut] using d1
  intro p
  apply d2
  cases i <;> simpa [grad] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr p
end Cell

#print axioms Cell.nx
#print axioms Cell.nz
#print axioms Cell.cop
#print axioms Cell.exceptional
end
end SigmaCargo
