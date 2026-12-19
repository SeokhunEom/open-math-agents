import SigmaTallOrders

/-! A finite family of charts indexed by the power bound accounts for the repeated prime. -/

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

inductive Chart (w : ℕ) where
  | base
  | other
  | next
  | critical (j k : Fin (3*w+1))
deriving DecidableEq, Fintype

def point {T : Type} [Field T] (x a : T) : Chart w → T
  | .base => x
  | .other => a
  | .next => nextVal x a
  | .critical j k => cubic x^(k.val+1)/disc (a*x^2)^(j.val+1)

def factor {T : Type} [Field T] (x a : T) : Chart w → T
  | .base => 1
  | .other => -2
  | .next => cross x a/nextVal x a
  | .critical _ k => ((k.val+1:ℕ):T)*x*SigmaRank.slope x/cubic x

variable {x a y b N M r s t u v k j h m n : ℕ}

namespace Cell
variable (h0 : Cell w N x a y b)
include h0

lemma cast_disc : disc ((a:ℚ)*x^2)=(invariant (a*x^2):ℚ) := by
  have r := congrArg (Int.cast (R:=ℚ)) h0.cast
  simpa [disc] using r.symm

lemma point_ne (j : Chart w) : point (x:ℚ) (a:ℚ) j≠0 := by
  have xp := h0.xp
  have ap := h0.ap
  have hp := (invariant_size h0.input_high).1
  cases j with
  | base | other => simp only [point]; positivity
  | next => simp only [point,nextVal]; positivity
  | critical i j =>
    rw [point,h0.cast_disc]
    unfold cubic
    positivity

lemma factor_ne (j : Chart w) : factor (x:ℚ) (a:ℚ) j≠0 := by
  have xp := h0.xp
  have ap := h0.ap
  cases j with
  | base | other => norm_num [factor]
  | next =>
    rw [factor,cast_cross]
    exact div_ne_zero (Int.cast_ne_zero.mpr h0.nz) (h0.point_ne .next)
  | critical i j =>
    unfold factor cubic SigmaRank.slope
    positivity
end Cell

variable {P : FinPlace ℚ}

lemma part_val {e : Fin (3*w+1)} (h : 0< ord P (y:ℤ)) (z : 0< v) (f : PowerPart y v e) :
    P.abv (v:ℚ)=P.abv (y:ℚ)^e.val := by
  obtain ⟨_,c,co,r⟩ := f
  have cp : 0< c := Nat.pos_of_mul_pos_left (r ▸ z)
  rw [r,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,unit_nat h cp co,mul_one]

lemma switch_val {i j : Fin (3*w+1)} (h : 0< ord P (y:ℤ)) (zp : 0< y)
    (sp : 0< s) (tp : 0< t) (u : PowerPart y s i) (v : PowerPart y t j) :
    P.abv ((s:ℚ)^j.val/(t:ℚ)^i.val)=1 := by
  have n := P.abv.pos (by exact_mod_cast zp.ne' : (y:ℚ)≠0)
  rw [map_div₀,map_pow,map_pow,part_val h sp u,part_val h tp v,←pow_mul,
    ←pow_mul,mul_comm i.val j.val,div_self (by positivity)]

namespace Cell
variable (h0 : Cell w N x a y b)
include h0

lemma regular (pos : 0< ord P (y:ℤ)) (d : ¬ y∣(cross (x:ℤ) (a:ℤ)).natAbs) :
    ord P (y:ℤ)+fee (point (x:ℚ) a (Chart.next (w:=w))) P.place ≤ log (P.abv (factor (x:ℚ) a (Chart.next (w:=w)))) := by
  have u := unit_of pos h0.nz (Int.isCoprime_iff_nat_coprime.mpr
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
  rw [factor,cast_next,h0.next,cast_cross,map_div₀,u,Real.log_div one_ne_zero p.ne',
    Real.log_one,zero_sub,←Int.cast_natCast (R:=ℚ) (b*y^2)]
  change _ ≤ ord P ((b*y^2:ℕ):ℤ)
  rw [Nat.cast_mul,Nat.cast_pow,z]
  linarith [fee_bound (point (x:ℚ) a (Chart.next (w:=w))) P.place,ord.nonneg P (b:ℤ)]
end Cell

def Pays (P : FinPlace ℚ) (x a y : ℕ) (i : Chart w) :=
  ord P (y:ℤ)+fee (point (x:ℚ) a i) P.place ≤ log (P.abv (factor (x:ℚ) a i))

namespace Cell
variable (h0 : Cell w N x a y b)
include h0

lemma special (pos : 0< ord P (y:ℤ)) (d : y∣(cross (x:ℤ) (a:ℤ)).natAbs) :
    ∃ i : Chart w, Pays P x a y i := by
  obtain ⟨j,k,hj,hk,co⟩ := h0.orders d
  have jp := hj.1
  have kp := hk.1
  let J : Fin (3*w+1) := ⟨j.val-1,by omega⟩
  let K : Fin (3*w+1) := ⟨k.val-1,by omega⟩
  have je : J.val+1=j.val := by dsimp [J];omega
  have ke : K.val+1=k.val := by dsimp [K];omega
  have cp : 0< cubic x := by unfold cubic;positivity
  have fp : 0< k.val*x*SigmaRank.slope x := by
    have := h0.xp
    unfold SigmaRank.slope
    positivity
  refine ⟨.critical J K,?_⟩
  have hv : P.place.abv (point (x:ℚ) a (Chart.critical (w:=w) J K))=1 := by
    rw [point,je,ke,cast_cubic,h0.cast_disc]
    exact switch_val pos h0.yp cp (invariant_size h0.input_high).1 hj hk
  have gain := mark_order P co (h0.exceptional d).1 cp fp pos
  rw [Pays,fee_zero hv,add_zero,factor,ke,cast_cubic,cast_slope]
  simpa only [Nat.cast_mul] using gain

lemma price (P : FinPlace ℚ) : ∃ i : Chart w, Pays P x a y i := by
  by_cases pos : 0< ord P (y:ℤ)
  · by_cases d : y∣(cross (x:ℤ) (a:ℤ)).natAbs
    · exact h0.special pos d
    exact ⟨.next,h0.regular pos d⟩
  have le := le_of_not_gt pos
  by_cases good : P.abv (x:ℚ)=1
  · refine ⟨.base,?_⟩
    rw [Pays,point,factor,fee_zero (v:=P.place) good,add_zero,map_one,Real.log_one]
    exact le
  have px := ord_strict (by exact_mod_cast h0.xp.ne' : (x:ℤ)≠0)
    (by rw [Int.cast_natCast];exact good : P.abv (((x:ℤ):ℚ))≠1)
  have pr : x.Coprime 2 := by
    apply h0.px.coprime_iff_not_dvd.mpr
    intro d
    have z := Nat.le_of_dvd (by decide : 0<2) d
    have := h0.xbig
    omega
  have tw : P.abv (2:ℚ)=1 := by simpa using unit_nat px (by decide) pr
  refine ⟨.other,?_⟩
  rw [Pays,point,factor,fee_zero (v:=P.place) (unit_nat px h0.ap h0.xc),add_zero,
    map_neg_eq_map,tw,Real.log_one]
  exact le
end Cell

#print axioms Cell.price
#print axioms Cell.point_ne
#print axioms Cell.factor_ne
end
end SigmaTall
