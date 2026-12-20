import SigmaDuetBound

/-! An ordered pair of coprime prime roots with fixed product. -/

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

structure Cell (w M x a c y b : ℕ) : Prop where
  room : 3*(2*w)+1 ≤ M
  level : 256 ≤ M
  px : x.Prime
  pa : a.Prime
  py : y.Prime
  bp : 0 < b
  xa : x< a
  low : M< x
  high : M< y
  cp : 0< c
  cap : c*(x*a)^2 ≤ M^w
  eq : b*y^2+1=c*G x*G a

namespace Cell
variable (h : Cell w M x a c y b)
include h
lemma xp : 0< x := h.px.pos
lemma ap : 0< a := h.pa.pos
lemma yp : 0< y := h.py.pos
lemma big : 256< y := h.level.trans_lt h.high
lemma xbig : 256< x := h.level.trans_lt h.low
lemma xc : x.Coprime a := (Nat.coprime_primes h.px h.pa).mpr h.xa.ne
lemma next : out (x:ℚ) a c=(↑(b*y^2):ℚ) := by
  unfold out G
  apply sub_eq_of_eq_add
  exact_mod_cast (show (c:ℕ)*(x^2+x+1)*(a^2+a+1)=b*y^2+1 from h.eq.symm)
lemma residue : out (x:ZMod y) (a:ZMod y) (c:ZMod y)=0 := by
  have e := congrArg (Nat.cast (R:=ZMod y)) h.eq
  simp [G] at e
  unfold out G
  exact sub_eq_zero.mpr e.symm
lemma cop : y.Coprime c := by
  apply h.py.coprime_iff_not_dvd.mpr
  intro e
  have z := h.residue
  have f := (ZMod.natCast_eq_zero_iff ..).mpr e
  have : Fact y.Prime := ⟨h.py⟩
  simp [out,f] at z
end Cell

#print axioms Cell.xc
#print axioms Cell.next
#print axioms Cell.residue
#print axioms Cell.cop
end
end SigmaDuet
