import SigmaRankAll

/-! Bounded orders of the two critical polynomials for any fixed power cap. -/

namespace SigmaTall
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cubic slope disc nextVal vanish common simple invariant invariant_pos invariant_size
  cast_cubic cast_slope cast_cross cast_next ord_strict unit_of unit_nat fee_bound ld at_fixed next_diff
  ld_div ld_pow diff_cubic diff_disc profit ord_prod select_bound)
variable {w : ℕ}

variable {x a y b N M r s t u v k j h m n : ℕ}

structure Cell (w N x a y b : ℕ) : Prop where
  room : 3*w+1 ≤ N
  level : 256≤ N
  px : x.Prime
  pa : a.Prime
  py : y.Prime
  bp : 0< b
  ne : x≠a
  low : N< x
  high : N< y
  cap : a*x^2≤ N^w
  eq : b*y^2=nextVal x a

namespace Cell
variable (h0 : Cell w N x a y b)
include h0

lemma big : 256< y := h0.level.trans_lt h0.high
lemma xbig : 256< x := h0.level.trans_lt h0.low
lemma xp : 0< x := h0.px.pos
lemma ap : 0< a := h0.pa.pos
lemma yp : 0< y := h0.py.pos

lemma next : nextVal x a=b*y^2 := h0.eq.symm

lemma xc : x.Coprime a := (Nat.coprime_primes h0.px h0.pa).mpr h0.ne

lemma yx : ¬y∣x := by
  intro h
  have yx := (Nat.prime_dvd_prime_iff_eq h0.py h0.px).mp h
  have dx : x∣nextVal x a := by rw [h0.next,yx];exact dvd_mul_of_dvd_right (dvd_pow_self x (by decide)) _
  have f := Nat.dvd_sub dx (show x∣x*(a*x+a+x+1) from dvd_mul_right ..)
  rw [show nextVal x a=x*(a*x+a+x+1)+a by unfold nextVal;ring,Nat.add_sub_cancel_left] at f
  exact h0.ne ((Nat.prime_dvd_prime_iff_eq h0.px h0.pa).mp f)

lemma nz : cross (x:ℤ) (a:ℤ)≠0 := by
  intro e
  have z : x∣2*a := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨2*x+1-a,?_⟩
    unfold cross at e
    push_cast
    linear_combination -e
  have p := h0.xc.dvd_of_dvd_mul_right z
  have u := Nat.le_of_dvd (by decide : 0<2) p
  have := h0.xbig
  omega

lemma exceptional (d : y∣(cross (x:ℤ) (a:ℤ)).natAbs) :
    y∣cubic x ∧ (↑y:ℤ)∣disc (↑(a*x^2):ℤ) ∧ ¬ y∣slope x := by
  have : Fact y.Prime := ⟨h0.py⟩
  have e : nextVal (x:ZMod y) (a:ZMod y)=0 := by
    have r := congrArg (Nat.cast (R:=ZMod y)) h0.eq
    simpa [nextVal] using r.symm
  have z : cross (x:ZMod y) (a:ZMod y)=0 := by
    have f : (↑y:ℤ)∣cross (x:ℤ) (a:ℤ) := Int.natAbs_dvd_natAbs.mp d
    have k := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr f
    simpa [cross] using k
  have xp : (x:ZMod y)≠0 := fun f => h0.yx ((ZMod.natCast_eq_zero_iff ..).mp f)
  have w := vanish e z xp
  refine ⟨(ZMod.natCast_eq_zero_iff ..).mp ?_,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_,?_⟩
  · simpa [cubic] using w
  · simpa [disc] using common e w
  have n : (15:ZMod y)≠0 := by
    have g : ¬ y∣15 := fun t => (by have := h0.big;omega : 15< y).not_ge
      (Nat.le_of_dvd (by decide) t)
    simpa using (ZMod.natCast_eq_zero_iff 15 y).not.mpr g
  intro hy
  apply simple w n
  simpa [SigmaRank.slope] using (ZMod.natCast_eq_zero_iff ..).mpr hy
end Cell


lemma magnitude (hn : 256≤ N) (hy : N< y) (cap : m≤ N^w) :
    228*m^3< y^(3*w+1) := by
  calc
    _ ≤ N*(N^w)^3 := by gcongr;omega
    _ = N^(3*w+1) := by rw [mul_comm 3, pow_succ N (w*3), pow_mul, mul_comm]
    _ < _ := Nat.pow_lt_pow_left hy (by omega)

namespace Cell
variable (h0 : Cell w N x a y b)
include h0

lemma input_high : 256≤ a*x^2 := by
  have t := Nat.le_self_pow (by decide : 2≠0) x
  exact h0.xbig.le.trans (t.trans (Nat.le_mul_of_pos_left _ h0.ap))

lemma x_cap : x≤ N^w :=
  (Nat.le_self_pow (by decide : 2≠0) _).trans ((Nat.le_mul_of_pos_left _ h0.ap).trans h0.cap)

lemma cube_bound : cubic x< y^(3*w+1) := by
  apply lt_of_le_of_lt _ (magnitude h0.level h0.high h0.x_cap)
  have k := h0.px.one_lt
  have i := Nat.pow_le_pow_right h0.xp (by decide : 2≤3)
  have j := Nat.le_self_pow (by decide : 3≠0) x
  unfold cubic
  omega

lemma invariant_bound : invariant (a*x^2)< y^(3*w+1) := by
  apply lt_of_le_of_lt (invariant_size h0.input_high).2
  exact magnitude h0.level h0.high h0.cap

lemma cast : (invariant (a*x^2):ℤ)=disc (↑(a*x^2):ℤ) :=
  Int.toNat_of_nonneg (invariant_pos h0.input_high).1.le
end Cell

def PowerPart (p v : ℕ) (e : Fin (3*w+1)) :=
  0< e.val ∧ ∃ c : ℕ, p.Coprime c ∧ v=p^e.val*c

lemma exists_part (py : y.Prime) (vp : 0< v) (div : y∣v) (hi : v< y^(3*w+1)) :
    ∃ e : Fin (3*w+1), PowerPart y v e := by
  obtain ⟨j,c,n,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd vp.ne' y py.ne_one
  have lo : 0< j := by
    by_contra! z
    rw [show j=0 by omega,pow_zero,one_mul] at h
    exact n (h ▸ div)
  have le : y^j≤ v := Nat.le_of_dvd vp ⟨_,h⟩
  have ub : j<(3*w+1) := by
    by_contra! fail
    exact hi.not_ge ((Nat.pow_le_pow_right py.pos fail).trans le)
  exact ⟨⟨j,ub⟩,lo,c,py.coprime_iff_not_dvd.mpr n,h⟩

namespace Cell
variable (h0 : Cell w N x a y b)
include h0

lemma orders (d : y∣(cross (x:ℤ) (a:ℤ)).natAbs) :
    ∃ j k : Fin (3*w+1), PowerPart y (cubic x) j ∧ PowerPart y (invariant (a*x^2)) k ∧
      y.Coprime (k.val*x*slope x) := by
  obtain ⟨d1,d2,n⟩ := h0.exceptional d
  rw [←h0.cast,Int.natCast_dvd_natCast] at d2
  obtain ⟨j,e⟩ := exists_part h0.py (by unfold cubic;positivity) d1 h0.cube_bound
  obtain ⟨k,f⟩ := exists_part h0.py (invariant_size h0.input_high).1 d2 h0.invariant_bound
  have ck : y.Coprime k.val := by
    apply h0.py.coprime_iff_not_dvd.mpr
    intro h
    have l := Nat.le_of_dvd f.1 h
    have z := h0.room.trans_lt h0.high
    omega
  exact ⟨j,k,e,f,(ck.mul_right (h0.py.coprime_iff_not_dvd.mpr h0.yx)).mul_right
    (h0.py.coprime_iff_not_dvd.mpr n)⟩
end Cell

#print axioms Cell.orders
#print axioms Cell.cube_bound
#print axioms Cell.invariant_bound
end
end SigmaTall
