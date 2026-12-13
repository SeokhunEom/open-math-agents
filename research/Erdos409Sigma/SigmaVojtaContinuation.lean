import SigmaVojtaAll

/- Source: OpenAI Math (OAI modules at 0a7d702ba75db81ba09de7600adeefcd637588c1), Lean 4.34.1. -/

/-! Shifted geometric sums with moving coefficients and fixed exponent. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open Real (log)

namespace Shift


variable {e : ℕ}

def g {R : Type} [CommRing R] (e : ℕ) (y : R) (q : Param → R) : Bool → R
  | false => y
  | true => q .a*y^(e+1)+(q .b-q .a)*y-q .b

def dg {R : Type} [CommRing R] (e : ℕ) (y : R) (q : Param → R) : Bool → R
  | false => 1
  | true => ((e:R)+1)*q .a*y^e+(q .b-q .a)

def quot {R : Type} [Field R] (e : ℕ) (y : R) (q : Param → R) (j : Bool) :=
  dg e y q j / g e y q j

theorem deriv {I K : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    {y : K} {q : Param → K} {m : I → Param} {b : Basis (Option I) K Ω[K⁄ℚ]}
    (p : Frame y q m b) (j : Bool) :
    column b (D ℚ K (g e y q j)) = dg e y q j := by
  cases j
  · exact p.dy
  simp [g,dg,map_add,map_sub,Derivation.leibniz,Derivation.leibniz_pow,p.dc,p.dy,
    map_nsmul,smul_eq_mul]
  ring

theorem det {I K : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    {y : K} {q : Param → K} {m : I → Param} {b : Basis (Option I) K Ω[K⁄ℚ]}
    (p : Frame y q m b) (j : Bool) :
    quot e y q j = b.det (fun k => dlog ℚ (chart q m (g e y q j) k)) := by
  rw [p.jac,deriv p,quot]

lemma transport {K : Type} [Field K] {u : Ultrafilter ℕ} (φ : K →+* U u)
    {y : K} {q : Param → K} {Y : ℕ → ℚ} {Q : ℕ → Param → ℚ}
    (hy : φ y=liftQ u Y) (hq : ∀ l, φ (q l)=liftQ u (fun i => Q i l)) (j : Bool) :
    φ (g e y q j) = liftQ u (fun i => g e (Y i) (Q i) j) ∧
    φ (dg e y q j) = liftQ u (fun i => dg e (Y i) (Q i) j) ∧
    φ (quot e y q j) = liftQ u (fun i => quot e (Y i) (Q i) j) := by
  let t l i := Q i l
  have hp : φ (g e y q j) = liftQ u (fun i => g e (Y i) (Q i) j) := by
    have e : (fun i => g e (Y i) (Q i) j) = g e Y t j := by funext i; cases j <;> rfl
    rw [e]
    cases j <;> simp only [g,map_sub,map_mul,map_pow,map_add,hy,hq,t]
  have hs : φ (dg e y q j) = liftQ u (fun i => dg e (Y i) (Q i) j) := by
    have e : (fun i => dg e (Y i) (Q i) j) = dg e Y t j := by
      funext i
      cases j <;> simp [dg,t]
    rw [e]
    cases j <;> simp only [dg,map_sub,map_natCast,map_one,map_pow,map_mul,map_add,hy,hq,t]
  refine ⟨hp,hs,?_⟩
  rw [quot,map_div₀,hp,hs]
  exact (mk_div (fun i => dg e (Y i) (Q i) j) (fun i => g e (Y i) (Q i) j)).symm

#print axioms det
#print axioms transport
end Shift
end
end SigmaVojta

/-! Comparing the identity with a shifted geometric sum. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open Real (log)

namespace Shift

variable (e : ℕ)

def lv {I : Type} (m : I → Param) (Y : ℚ) (Q : Param → ℚ)
    (v : Place ℚ) (j : Bool) : ℝ :=
  Real.log (v.abv (quot e Y Q j)) - penalty v (chart Q m (g e Y Q j))

def total {I : Type} (m : I → Param) (Y : ℚ) (Q : Param → ℚ) (sel : Place ℚ → Bool) : ℝ :=
  ∑ᶠ v : Place ℚ, v.weight * lv e m Y Q v (sel v)

variable {u : Ultrafilter ℕ} {H L : ℕ → ℝ} {Y : ℕ → ℚ} {Q : ℕ → Param → ℚ}

lemma withFrame {I K : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    [Algebra.EssFiniteType ℚ K]
    {y : K} {q : Param → K} {m : I → Param} {b : Basis (Option I) K Ω[K⁄ℚ]}
    (p : Frame y q m b) (φ : K →+* U u)
    (hy : φ y=liftQ u Y) (hq : ∀ l, φ (q l)=liftQ u (fun i => Q i l))
    (hp : ∀ i j, g e (Y i) (Q i) j ≠ 0) (hs : ∀ i j, dg e (Y i) (Q i) j ≠ 0)
    (lim : Tendsto H u atTop)
    (ht : ∀ z, ∃ C, ∀ᶠ i in u, height ((φ z).rep i) ≤ C*H i)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in u, ∀ sel, total e m (Y i) (Q i) sel ≤ charge ℚ ℚ + ε*H i := by
  let f := fun j => chart q m (g e y q j)
  have l := transport (e:=e) φ hy hq
  have hf : ∀ j k, f j k ≠ 0 := by
    intro j k
    cases k with
    | some k => exact p.nz k
    | none =>
      change g e y q j ≠ 0
      have t : φ (g e y q j) ≠ 0 := by
        rw [(l j).1]
        exact mk_ne_zero.mpr (.of_forall fun i => hp i j)
      exact fun h => t (by rw [h,map_zero])
  have hr (j) : quot e y q j ≠ 0 := by
    have t : φ (quot e y q j) ≠ 0 := by
      rw [(l j).2.2]
      exact mk_ne_zero.mpr (.of_forall fun i => div_ne_zero (hs i j) (hp i j))
    exact fun h => t (by rw [h,map_zero])
  have hd : ∃ r : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ r := ⟨_,fun _ => le_rfl⟩
  have w := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd lim (cheap_Q lim) ht b f hf (quot e y q) (det p) hr he
  have ev : ∀ᶠ i in u, ∀ j, quot e (Y i) (Q i) j=(φ (quot e y q j)).rep i :=
    eventually_all.mpr fun j => mk_eq_iff.mp (l j).2.2.symm
  have ef : ∀ᶠ i in u, ∀ j k, chart (Q i) m (g e (Y i) (Q i) j) k=(φ (f j k)).rep i := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    cases k with
    | none => exact mk_eq_iff.mp (l j).1.symm
    | some k => exact mk_eq_iff.mp (hq (m k)).symm
  filter_upwards [ev,ef,w] with i aj ax h sel
  simpa only [total,lv,←aj,←ax] using h sel

theorem upper (hl : Tendsto L u atTop) (hh : Tendsto H u atTop)
    (yl : liftQ u Y ∉ small hl) (yh : liftQ u Y ∈ small hh)
    (cl : ∀ k, liftQ u (fun i => Q i k) ∈ small hl)
    (ch : ∀ k, liftQ u (fun i => Q i k) ∈ small hh)
    (hp : ∀ i j, g e (Y i) (Q i) j ≠ 0) (hs : ∀ i j, dg e (Y i) (Q i) j ≠ 0)
    {ε : ℝ} (he : 0<ε) :
    ∃ (I : Type) (_ : Fintype I) (m : I → Param), ∀ᶠ i in u, ∀ sel,
      total e m (Y i) (Q i) sel ≤ charge ℚ ℚ + ε*H i := by
  classical
  obtain ⟨K,_,_,_,φ,y,q,hy,hq,ind,gen,ht⟩ :=
    generate hl hh (liftQ u Y) (fun k => liftQ u (fun i => Q i k)) yl yh cl ch
  obtain ⟨I,fi,m,b,r⟩ := frame y q ind gen
  exact ⟨I,fi,m,withFrame e r φ hy hq hp hs hh ht he⟩


#print axioms upper
end Shift
end
end SigmaVojta

/-! An integer certificate for the derivative of a shifted geometric sum. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open Real (log)

namespace Shift


def cert {R : Type} [CommRing R] (e : ℕ) (A B : R) :=
  ((e:R)+1)*A*(((e:R)+1)*B)^e+(B-A)*((e:R)*(B-A))^e

lemma smooth (e : ℕ) (y : ℤ) (q : Param → ℤ) (v : FinPlace ℚ)
    (cr : cert e (q .a) (q .b) ≠ 0) :
    min (ord v (g e y q true)) (ord v (dg e y q true)) ≤
      ord v (cert e (q .a) (q .b)) := by
  let G := g e y q true
  let D := dg e y q true
  let h : ℤ := Int.gcd G D
  let A := q .a
  let B := q .b
  let U := (e:ℤ)*(B-A)
  let V := ((e:ℤ)+1)*B
  have m : V ≡ U*y [ZMOD h] := by
    rw [Int.modEq_iff_dvd]
    have eq : U*y-V=((e:ℤ)+1)*G-y*D := by
      unfold U V G D A B
      rw [g,dg,pow_succ]
      ring
    rw [eq]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left G D) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right G D) _)
  have hv : cert e A B ≡ D*U^e [ZMOD h] := by
    have a := ((m.pow e).mul_left (((e:ℤ)+1)*A)).add_right ((B-A)*U^e)
    have eq : ((e:ℤ)+1)*A*(U*y)^e + (B-A)*U^e = D*U^e := by
      rw [mul_pow]
      unfold D A B
      rw [dg]
      ring
    rw [←eq]
    exact a
  have hcr : h ∣ cert e A B := Int.modEq_zero_iff_dvd.mp (hv.trans
    (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Int.gcd_dvd_right G D) _)))
  obtain ⟨t,ht⟩ := hcr
  apply ord.linear v (Int.gcdA G D*t) (Int.gcdB G D*t) cr
  change cert e A B = _ * G + _ * D
  rw [ht,show h=G*Int.gcdA G D+D*Int.gcdB G D from Int.gcd_eq_gcd_ab G D]
  ring

theorem cert_pos {e : ℕ} (he : 1≤e) {A B : ℤ} (ha : 0<A) (hb : 2*A≤3*B) :
    0 < cert e A B := by
  have bp : 0<B := by omega
  have ep : 0 < (e:ℤ) := by omega
  have pos : 0<((e:ℤ)+1)*A := by positivity
  have xp : 0<((e:ℤ)+1)*B := by positivity
  unfold cert
  by_cases ba : A≤B
  · exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr ba)
      (pow_nonneg (mul_nonneg ep.le (sub_nonneg.mpr ba)) _))
  have ab : |B-A|<((e:ℤ)+1)*A := by rw [abs_lt]; constructor <;> nlinarith
  have m : |(e:ℤ)*(B-A)|≤((e:ℤ)+1)*B := by
    rw [abs_le]
    constructor <;> nlinarith
  have b : |(B-A)*((e:ℤ)*(B-A))^e| < ((e:ℤ)+1)*A*(((e:ℤ)+1)*B)^e := by
    rw [abs_mul,abs_pow]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) m e)
      (abs_nonneg _)) (mul_lt_mul_of_pos_right ab (pow_pos xp e))
  have := (abs_lt.mp b).1
  linarith

#print axioms smooth
#print axioms cert_pos
end Shift
end
end SigmaVojta

/-! Repeated prime factors save their full order above the first occurrence. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open Real (log)

namespace Shift


def bad (e : ℕ) (q : Param → ℤ) := params q * cert e (q .a) (q .b)
structure Data (e : ℕ) (y t x : ℤ) (q : Param → ℤ) : Prop where
  yp : 0<y
  tp : 0<t
  xp : 0<x
  qn : ∀ k, q k≠0
  cn : cert e (q .a) (q .b) ≠ 0
  eq : g e y q true=t*x
  sn : dg e y q true ≠ 0
  cover : ∃ a : ℕ, x ∣ t^a

lemma val_cast (e : ℕ) (y : ℤ) (q : Param → ℤ) (j : Bool) :
    g e (y:ℚ) (rational q) j = ((g e y q j : ℤ) : ℚ) := by
  cases j <;> simp [g,rational]

lemma der_cast (e : ℕ) (y : ℤ) (q : Param → ℤ) (j : Bool) :
    dg e (y:ℚ) (rational q) j = ((dg e y q j : ℤ) : ℚ) := by
  cases j <;> simp [dg,rational]

namespace Data
variable {e : ℕ} {y t x : ℤ} {q : Param → ℤ} (s : Data e y t x q)
include s

lemma bn : bad e q≠0 := mul_ne_zero (params_nz s.qn) s.cn

lemma pn (j : Bool) : g e (y:ℚ) (rational q) j ≠ 0 := by
  rw [val_cast]
  have h : g e y q j ≠ 0 := by
    cases j
    · exact s.yp.ne'
    exact s.eq.symm ▸ mul_ne_zero s.tp.ne' s.xp.ne'
  exact_mod_cast h

lemma dn (j : Bool) : dg e (y:ℚ) (rational q) j ≠ 0 := by
  rw [der_cast]
  have h : dg e y q j ≠ 0 := by
    cases j
    · exact one_ne_zero
    exact s.sn
  exact_mod_cast h

variable {I : Type} (m : I → Param) (v : FinPlace ℚ)

lemma pen :
    penalty v.place (chart (rational q) m ((t*x:ℤ):ℚ)) ≤
      ord v (params q) + ord v t := by
  by_cases le : step v.place ≤ ord v (params q)+ord v t
  · exact (penalty_le ..).trans le
  have np := ord.nonneg v (params q)
  have nt := ord.nonneg v t
  have units : ∀ k, v.place.abv (chart (rational q) m ((t*x:ℤ):ℚ) k)=1 := by
    intro k
    cases k with
    | some i =>
      exact ord.unit_of_lt v (s.qn (m i)) (by linarith only [nt,le,ord_param v s.qn (m i)])
    | none =>
      have ut := ord.unit_of_lt v s.tp.ne' (by linarith)
      obtain ⟨a,b,hb⟩ := s.cover
      have ux : v.abv (x:ℚ)=1 := by
        have h : v.abv ((t^a:ℤ):ℚ) = 1 := by rw [Int.cast_pow,map_pow,ut,one_pow]
        rw [hb,Int.cast_mul,map_mul] at h
        exact le_antisymm (ord.unit_bound v x) (h ▸
          mul_le_of_le_one_right (apply_nonneg _ _) (ord.unit_bound v b))
      change v.abv ((t*x:ℤ):ℚ)=1
      rw [Int.cast_mul,map_mul,ut,ux,one_mul]
  rw [penalty_of_unit units]
  positivity

lemma gain : ord v x - ord v (dg e y q true) - ord v (params q) ≤
    lv e m y (rational q) v.place true := by
  have hs : log (v.place.abv (quot e (y:ℚ) (rational q) true)) =
      ord v t + ord v x - ord v (dg e y q true) := by
    rw [quot,der_cast,val_cast,s.eq,map_div₀]
    change log (v.abv ((dg e y q true:ℤ):ℚ) / v.abv ((t*x:ℤ):ℚ))=_
    rw [Real.log_div (ord.pos v s.sn).ne' (ord.pos v (mul_ne_zero s.tp.ne' s.xp.ne')).ne',
      ←ord.mul v s.tp.ne' s.xp.ne']
    unfold ord
    ring
  rw [lv,hs,val_cast,s.eq]
  linarith only [s.pen m v]

theorem local_gain :
    ∃ j, ord v x - ord v (bad e q) ≤ lv e m y (rational q) v.place j := by
  rw [bad,ord.mul v (params_nz s.qn) s.cn]
  rcases min_le_iff.mp (smooth e y q v s.cn) with h|h
  · rw [s.eq,ord.mul v s.tp.ne' s.xp.ne'] at h
    refine ⟨false,?_⟩
    have a : -ord v (params q) ≤ lv e m y (rational q) v.place false :=
      local_default m v s.qn s.yp.ne'
    linarith only [a,h,ord.nonneg v t]
  exact ⟨true,by linarith only [s.gain m v,h]⟩

end Data

#print axioms Data.local_gain
end Shift
end
end SigmaVojta

/-! A lower bound from the repeated factors of one shifted value. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open Real (log)
open Gauge

namespace Shift


namespace Data
variable {e : ℕ} {y t x : ℤ} {q : Param → ℤ} (s : Data e y t x q)
include s

lemma hn {I : Type} [Finite I] (m : I → Param) (sel : Place ℚ → Bool) :
    HasMean (fun v => lv e m y (rational q) v (sel v)) (total e m y (rational q) sel) := by
  have hf (j : Bool) (k : Option I) :
      chart (rational q) m (g e (y:ℚ) (rational q) j) k ≠ 0 := by
    cases k with
    | none => exact s.pn j
    | some i =>
      change (q (m i) : ℚ) ≠ 0
      exact_mod_cast s.qn (m i)
  exact ⟨(finiteSupport_log (quot e (y:ℚ) (rational q)) sel).sub (finiteSupport_penalty hf sel),rfl⟩

theorem lower {I : Type} [Finite I] (m : I → Param) :
    ∃ sel, log (x:ℝ)-log (bad e q:ℝ)-log (y:ℝ) ≤ total e m y (rational q) sel := by
  let L := log (x:ℝ)-log (bad e q:ℝ)-log (y:ℝ)
  have pick (v : Place ℚ) : ∃ j, arch v L + log (v.abv (bad e q:ℚ)) -
      log (v.abv (x:ℚ)) ≤ lv e m y (rational q) v j := by
    cases v with
    | inf v =>
      refine ⟨false,?_⟩
      have inf : lv e m (y:ℚ) (rational q) (.inf v) false = -log (y:ℝ) := inf_eq m y q v
      rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),inf_log,inf_log,inf]
      unfold L
      exact le_of_eq (by ring)
    | fin v =>
      obtain ⟨j,hj⟩ := s.local_gain m v
      refine ⟨j,?_⟩
      rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h))]
      apply le_trans _ hj
      simp only [Place.abv_fin,ord]
      exact le_of_eq (by ring)
  choose sel h using pick
  have a := ((hasMean_arch (P:=Place ℚ) L).add
    (hasMean_log (bad e q:ℚ))).sub (hasMean_log (x:ℚ))
  have l := a.le (s.hn m sel) h
  exact ⟨sel,by simpa only [add_zero,sub_zero] using l⟩

end Data

#print axioms Data.lower
end Shift
end
end SigmaVojta

/-! The derivative loss is a polynomial in the moving parameters. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open Real (log)

namespace Shift


lemma bad_small (e : ℕ) {u : Ultrafilter ℕ} {L : ℕ → ℝ} (hl : Tendsto L u atTop)
    {q : ℕ → Param → ℤ} (hc : ∀ k, liftQ u (fun i => rational (q i) k) ∈ small hl) :
    liftQ u (fun i => (bad e (q i):ℚ)) ∈ small hl := by
  let p k i := rational (q i) k
  have h : (fun i => (bad e (q i):ℚ)) = p .a*p .b*p .c*p .d*cert e (p .a) (p .b) := by
    funext i
    simp [bad,params,cert,p,rational]
  rw [h]
  have a : liftQ u (p .a) ∈ small hl := hc _
  have b : liftQ u (p .b) ∈ small hl := hc _
  have c : liftQ u (p .c) ∈ small hl := hc _
  have d : liftQ u (p .d) ∈ small hl := hc _
  have n : (e:U u) ∈ small hl := natCast_mem _ _
  have n1 := add_mem n (one_mem (small hl))
  simp only [cert,map_mul,map_add,map_sub,map_pow,map_natCast,map_one]
  exact mul_mem (mul_mem (mul_mem (mul_mem a b) c) d) (add_mem
    (mul_mem (mul_mem n1 a) (pow_mem (mul_mem n1 b) _))
    (mul_mem (sub_mem b a) (pow_mem (mul_mem n (sub_mem b a)) _)))

theorem impossible {e : ℕ} {u : Ultrafilter ℕ} {L : ℕ → ℝ} (hl : Tendsto L u atTop)
    {y x t : ℕ → ℤ} {q : ℕ → Param → ℤ}
    (s : ∀ i, Data e (y i) (t i) (x i) (q i))
    (smallC : ∀ i k, height (rational (q i) k) ≤ L i)
    (big : ∀ C : ℝ, ∀ᶠ i in u, C * L i < log (y i:ℝ))
    (prod : ∀ i, 4*log (y i:ℝ) ≤ 3*log (x i:ℝ) + L i) :
    False := by
  let Y i := (y i:ℚ)
  let Q i := rational (q i)
  let H i := log (y i:ℝ)
  have l1 : ∀ᶠ i in u, L i ≤ H i := (big 1).mono fun i h => by simpa [H] using h.le
  have hh : Tendsto H u atTop := tendsto_atTop_mono' _ l1 hl
  have eq (i) : height (Y i)=H i := log_of_int (s i).yp.ne'
  have yl : liftQ u Y ∉ small hl := by
    intro a0
    obtain ⟨C,h⟩ := mk_mem_bddHeight.mp a0
    obtain ⟨i,m,n⟩ := (h.and (big C)).exists
    exact n.not_ge ((eq i).symm.le.trans m)
  have yh : liftQ u Y ∈ small hh :=
    mk_mem_bddHeight.mpr ⟨1,.of_forall fun i => by rw [one_mul,eq]⟩
  have cl (k) : liftQ u (fun i => Q i k) ∈ small hl :=
    mk_mem_bddHeight.mpr ⟨1,.of_forall fun i => by rw [one_mul]; exact smallC i k⟩
  have ch (k) : liftQ u (fun i => Q i k) ∈ small hh :=
    mk_mem_bddHeight.mpr ⟨1,l1.mono fun i h => by rw [one_mul]; exact (smallC i k).trans h⟩
  obtain ⟨I,_,m,h⟩ := upper e hl hh yl yh cl ch (fun i => (s i).pn) (fun i => (s i).dn)
    (by norm_num : (0:ℝ)<1/6)
  obtain ⟨D0,hD⟩ := mk_mem_bddHeight.mp (bad_small e (q:=q) hl cl)
  obtain ⟨i,b0,c0,d0,e0⟩ :=
    (h.and (hD.and ((big (6*D0+8)).and (hl.eventually (eventually_ge_atTop (charge ℚ ℚ)))))).exists
  obtain ⟨sel,lo⟩ := (s i).lower m
  have hi := lo.trans (b0 sel)
  rw [log_of_int (s i).bn] at c0
  unfold H at hi
  linarith only [hi,c0,d0,e0,prod i]


#print axioms bad_small
#print axioms impossible
end Shift
end
end SigmaVojta

/-! A uniform polynomial bound for every fixed exponent. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open Real (log)

namespace Shift


variable (e : ℕ)

theorem uniform_log :
    ∃ C : ℕ, ∀ y x t q, Data e y t x q → ∀ L : ℝ, 1 ≤ L →
      (∀ k, height (rational q k) ≤ L) →
      4*log (y:ℝ) ≤ 3*log (x:ℝ)+L →
      log (y:ℝ) ≤ C*L := by
  by_contra! fail
  choose y x t q s B hb hc hprod high using fun n : ℕ => fail ((n+1)^2)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let L := fun i : ℕ => ((i:ℝ)+1)*B i
  have tl : Tendsto Nat.cast u (atTop : Filter ℝ) :=
    tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)
  have bl (i : ℕ) : B i ≤ L i := by
    have := hb i
    unfold L
    nlinarith [show 0 ≤ (i:ℝ) by positivity]
  have hl : Tendsto L u atTop := by
    apply tendsto_atTop_mono _ tl
    intro i
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (hb i))
  apply impossible hl s (fun i k => (hc i k).trans (bl i)) _
    (fun i => (hprod i).trans (by gcongr; exact bl i))
  intro C
  filter_upwards [tl.eventually (eventually_ge_atTop C)] with i hi
  apply lt_of_le_of_lt _ (high i)
  have bp : 0 < B i := lt_of_lt_of_le zero_lt_one (hb i)
  dsimp [L]
  push_cast
  rw [←mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hi.trans (le_add_of_nonneg_right zero_le_one)) (by positivity)) bp.le


theorem bound :
    ∃ C : ℕ, 0<C ∧ ∀ y x t q, Data e y t x q → ∀ B : ℤ, 4 ≤ B →
      (∀ k, |q k| ≤ B) → y^4 ≤ B*x^3 → y ≤ B^C := by
  obtain ⟨C,w⟩ := uniform_log e
  refine ⟨C+1,Nat.succ_pos _,?_⟩
  intro y x t q s B b4 hc p1
  have bp : 0<B := by omega
  have lb := log_scale b4
  have cost (k : Param) : height (rational q k) ≤ log (B:ℝ) := by
    rw [rational,log_of_int (s.qn _),←Real.log_abs]
    exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast s.qn k)) (by exact_mod_cast hc k)
  have yp : 0<(y:ℝ) := by exact_mod_cast s.yp
  have xp : 0<(x:ℝ) := by exact_mod_cast s.xp
  have est := Real.log_le_log (by positivity : 0<(y:ℝ)^4) (show (y:ℝ)^4 ≤ B*(x:ℝ)^3 by
    exact_mod_cast p1)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at est
  norm_num at est
  have h := w y x t q s _ lb cost (by linarith only [est])
  have up : log (y:ℝ) ≤ log ((B:ℝ)^(C+1)) := by
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one]
    linarith only [h,lb]
  exact_mod_cast (Real.log_le_log_iff yp (by positivity)).mp up

theorem control : ∃ C : ℕ, 0<C ∧ ∀ y A D t x B : ℕ,
    1<y → 0<A → 2*A≤3*D → 0<t → 0<x → 4≤B → A≤B → D≤B →
    A*y^(e+1)+D*y = t*x+A*y+D → (∃ j : ℕ, x ∣ t^j) →
    y^4 ≤ B*x^3 → 1≤e → y ≤ B^C := by
  obtain ⟨C,cp,w⟩ := bound e
  refine ⟨C,cp,?_⟩
  intro y A D t x B h a d t1 x1 b ab db eq cv big ep
  let q := label A D 1 1
  have v : 0<D := by omega
  have sn : 0 < dg e (y:ℤ) q true := by
    simp only [dg,q,label]
    have p : (1:ℤ)≤(y:ℤ)^e := one_le_pow₀ (by omega)
    have r : (A:ℤ) ≤ ((e:ℤ)+1)*A := by nlinarith
    have z := mul_le_mul_of_nonneg_left p (by positivity : (0:ℤ)≤((e:ℤ)+1)*A)
    linarith
  have g1 : g e (y:ℤ) q true=(t:ℤ)*x := by
    have t0 : (A:ℤ)*y^(e+1)+D*y=t*x+(A:ℤ)*y+D := by exact_mod_cast eq
    simp only [g,q,label]
    linear_combination t0
  have s : Data e (y:ℤ) t x q := by
    refine ⟨by omega,by omega,by omega,?_,?_,g1,sn.ne',?_⟩
    · intro k
      cases k <;> simp only [q,label] <;> omega
    · exact (cert_pos ep (by change 0<(A:ℤ); omega) (by change 2*(A:ℤ)≤3*D; omega)).ne'
    · obtain ⟨j,hj⟩ := cv
      exact ⟨j,by exact_mod_cast hj⟩
  have ub (k) : |q k|≤(B:ℤ) := by
    cases k <;> simp only [q,label,abs_le] <;> omega
  exact_mod_cast w _ _ _ _ s (B:ℤ) (by omega) ub (by exact_mod_cast big)

#print axioms control
end Shift
end
end SigmaVojta

/-! Composing the intervening simple-prime steps at any exponent. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma


def PowerRow (x c p e : ℕ) : Prop := 1<c ∧ p.Prime ∧ c.Coprime p ∧ x=c*p^e

namespace Shift

structure Arc (S w A M P Q Z : ℕ) : Prop where
  mp : 0<M
  qp : 0<Q
  lo : 3*Q≤P
  mb : M≤A
  pb : P≤A^2
  zb : Z≤P*M
  eqn : M*w+Q=P*S+Z


lemma begin_at {d p e w : ℕ} (hd : 1<d) (co : d.Coprime p)
    (step : w+1=σ 1 (d*p^e)) :
    Arc (σ 1 (p^e)) w d 1 (σ 1 d) 1 0 := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (co.pow_right e)] at step
  have ge := sigma_ge hd
  exact ⟨by decide,by decide,by omega,by omega,sigma_sq_bound _,by omega,
    by simpa only [one_mul,add_zero] using step⟩

lemma Arc.next {S w A M P Q Z c r w' : ℕ} (h : Arc S w A M P Q Z)
    (hc : 1<c) (pr : r.Prime) (co : c.Coprime r)
    (eq : w=c*r) (step : w'+1=σ 1 w) :
    Arc S w' (A*c) (M*c) (P*σ 1 c) (Q*σ 1 c) (σ 1 c * Z + M*c*(σ 1 c - 1)) := by
  have v : σ 1 r = r+1 := by
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) pr
  rw [eq,isMultiplicative_sigma.map_mul_of_coprime co,v] at step
  have ge := sigma_ge hc
  have sp : 0<σ 1 c := by omega
  refine ⟨Nat.mul_pos h.mp (by omega),Nat.mul_pos h.qp sp,?_,Nat.mul_le_mul_right _ h.mb,
    (Nat.mul_le_mul h.pb (sigma_sq_bound _)).trans_eq (mul_pow _ _ _).symm,?_,?_⟩
  · rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ h.lo
  · have pp := h.lo
    have qp := h.qp
    have pc : P+c≤P*c := by nlinarith [Nat.mul_le_mul (show 2≤P by omega) hc]
    calc
      _ ≤ σ 1 c * (P*M) + M*c*σ 1 c :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h.zb) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = (P+c)*(M*σ 1 c) := by ring
      _ ≤ P*c*(M*σ 1 c) := Nat.mul_le_mul_right _ pc
      _ = _ := by ring
  · have t := h.eqn
    rw [eq] at t
    have sn : σ 1 c - 1 + 1 = σ 1 c := by omega
    linear_combination σ 1 c * t + M*c*step - M*c*sn

variable {x c : ℕ → ℕ} {i j p e : ℕ}

theorem run (step : ∀ n, x (n+1)+1=σ 1 (x n))
    (a : PowerRow (x i) (c i) p e) (ij : i<j)
    (rows : ∀ l, i<l → l<j → SimpleRow (x l) (c l)) :
    ∃ M P Q Z, Arc (σ 1 (p^e)) (x j) (∏ l ∈ Ico i j, c l) M P Q Z := by
  induction j, ij using Nat.le_induction with
  | base =>
    rw [prod_Ico_succ_top le_rfl, Ico_self, prod_empty, one_mul]
    obtain ⟨hc,_,co,v⟩ := a
    exact ⟨_,_,_,_,begin_at hc co (v ▸ step i)⟩
  | succ n hn ih =>
    obtain ⟨M,P,Q,Z,h⟩ := ih (fun l il ln => rows l il (by omega))
    obtain ⟨hc,t,pr,co,eq⟩ := rows n hn (by omega)
    rw [prod_Ico_succ_top (by omega)]
    exact ⟨_,_,_,_,h.next hc pr co eq (step n)⟩


theorem Arc.identity {p w A M P Q Z D : ℕ} (pr : p.Prime)
    (h : Arc (σ 1 (p^e)) w A M P Q Z) (hd : D+Q=P+Z) :
    P*p^(e+1)+D*p=(p-1)*M*w+P*p+D := by
  have geo : σ 1 (p^e)*(p-1)+1=p^(e+1) := by
    rw [sigma_one_apply_prime_pow pr,geom_sum_mul_of_one_le pr.pos,
      Nat.sub_add_cancel (show 1 ≤ p^(e+1) from pow_pos pr.pos _)]
  have eq : p-1+1=p := Nat.sub_add_cancel pr.pos
  linear_combination (p-1)*hd - (p-1)*h.eqn - P*geo + P*eq - D*eq

theorem Arc.base {p w A M P Q Z : ℕ} (pr : p.Prime) (ep : 1≤e)
    (h : Arc (σ 1 (p^e)) w A M P Q Z) :
    p^e ≤ M*w := by
  have p1 := sigma_ge (one_lt_pow₀ pr.one_lt (by omega : e≠0))
  have qp := h.qp
  have lo := h.lo
  have eq := h.eqn
  have l := Nat.mul_le_mul_left P p1
  nlinarith [Nat.le_mul_of_pos_left (p^e) (show 0<P by omega)]

#print axioms run
#print axioms Arc.identity
#print axioms Arc.base
end Shift
end
end SigmaVojta

/-! A fixed power followed by an endpoint with a large repeated part. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Shift


lemma enough {p e w M x B : ℕ} (ep : 2≤e) (pp : 0<p) (xp : 0<x)
    (bp : 0<B) (st : p^e ≤ M*w)
    (a : (3≤e ∧ M*w≤B*x^2) ∨ (M*w)^2 ≤ B^2*x^3) :
    p^4 ≤ B^2*x^3 := by
  rcases a with ⟨ge,up⟩|up
  · have v := (Nat.pow_le_pow_right pp ge).trans (st.trans up)
    apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    calc
      _ = (p^3)^4 := by ring
      _ ≤ (B*x^2)^4 := Nat.pow_le_pow_left v _
      _ = B^4*x^8 := by ring
      _ ≤ B^6*x^9 := Nat.mul_le_mul (Nat.pow_le_pow_right bp (by decide))
        (Nat.pow_le_pow_right xp (by decide))
      _ = _ := by ring
  rw [show p^4=(p^2)^2 by ring]
  exact (Nat.pow_le_pow_left ((Nat.pow_le_pow_right pp ep).trans st) 2).trans up

theorem endpoints (e : ℕ) (ep : 2≤e) :
    ∃ C : ℕ, 0<C ∧ ∀ p w A M P Q Z B x t : ℕ,
    p.Prime → Arc (σ 1 (p^e)) w A M P Q Z →
    A ≤ B → 0<t → 0<x → w=t*x → (∃ j : ℕ, x ∣ t^j) →
    ((3≤e ∧ M*w≤B*x^2) ∨ (M*w)^2 ≤ B^2*x^3) →
    p ≤ (2*B)^C := by
  obtain ⟨C,cp,u⟩ := control e
  refine ⟨3*C,by omega,?_⟩
  intro p w A M P Q Z B x t pr a ba tp xp wx cv big
  let D := P+Z-Q
  have lo := a.lo
  have qp := a.qp
  have pp := pr.one_lt
  have mp := a.mp
  have mb := a.mb.trans ba
  have pb := a.pb.trans (Nat.pow_le_pow_left ba 2)
  have bp : 0<B := by omega
  have le : B^2 ≤ B^3 := Nat.pow_le_pow_right bp (by decide)
  have zb : Z≤B^3 := a.zb.trans ((Nat.mul_le_mul pb mb).trans_eq (pow_succ B 2).symm)
  have hd : D+Q=P+Z := by unfold D; omega
  have g1 := a.identity pr hd
  have g2 : (p-1)*M*w = ((p-1)*M*t)*x := by rw [wx]; ring
  rw [g2] at g1
  have b8 : (2*B)^3=8*B^3 := by ring
  have b3 : 0<B^3 := pow_pos bp _
  rw [pow_mul]
  refine u p P D ((p-1)*M*t) x ((2*B)^3) pp (by omega) (by omega)
    (Nat.mul_pos (Nat.mul_pos (by omega) mp) tp) xp (by omega) (by omega) (by omega)
    g1 ?_ ?_ (by omega)
  · obtain ⟨j,hj⟩ := cv
    exact ⟨j,hj.trans (pow_dvd_pow_of_dvd (dvd_mul_left _ _) _)⟩
  exact (enough ep pr.pos xp bp (a.base pr (by omega)) big).trans
    (Nat.mul_le_mul_right _ (by omega))

#print axioms endpoints
end Shift
end
end SigmaVojta

/-! Two arbitrary prime powers where the first exponent is fixed. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Shift


lemma arc_pair {p e w A M P Q Z m q f : ℕ}
    (a : Arc (σ 1 (p^e)) w A M P Q Z) (qp : 0<q)
    (wf : w=m*q^f) (f2 : 2≤f) (high : 3≤e ∨ 3≤f) :
    (3≤e ∧ M*w≤A*m*(q^(f-1))^2) ∨ (M*w)^2 ≤ (A*m)^2*(q^(f-1))^3 := by
  have b : M*w ≤ A*m*q^f := by
    rw [wf,←mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a.mb)
  rcases high with h|h
  · left
    refine ⟨h,b.trans (Nat.mul_le_mul_left _ ?_)⟩
    rw [←pow_mul]
    exact Nat.pow_le_pow_right qp (by omega)
  right
  apply (Nat.pow_le_pow_left b 2).trans
  rw [mul_pow,←pow_mul,←pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right qp (by omega))

theorem pair (e : ℕ) (ep : 2≤e) :
    ∃ C : ℕ, 0<C ∧ ∀ x c : ℕ → ℕ, (∀ n, x (n+1)+1=σ 1 (x n)) →
    ∀ i j p q f, i<j → 2≤f → 5≤e+f →
    PowerRow (x i) (c i) p e → PowerRow (x j) (c j) q f →
    (∀ l, i<l → l<j → SimpleRow (x l) (c l)) →
    x i ≤ (2*(∏ l ∈ Ico i (j+1), c l))^C := by
  obtain ⟨C,_,h⟩ := endpoints e ep
  refine ⟨C*e+1,by omega,?_⟩
  intro x c step i j p q f ij f2 ef a b rows
  obtain ⟨M,P,Q,Z,t⟩ := run step a ij rows
  let A := ∏ l ∈ Ico i j, c l
  have cj := Nat.zero_lt_of_lt b.1
  have ci : c i ≤ A := by
    unfold A
    rw [prod_eq_prod_Ico_succ_bot ij]
    apply Nat.le_mul_of_pos_right
    exact prod_pos fun l hl => Nat.zero_lt_of_lt
      (rows l (mem_Ico.mp hl).1 (mem_Ico.mp hl).2).1
  have qp := b.2.1.pos
  have low := arc_pair t qp b.2.2.2 f2 (by omega)
  have bp := h p _ A _ _ _ _ (A*c j) (q^(f-1)) (c j*q) a.2.1 t
    (Nat.le_mul_of_pos_right _ cj) (Nat.mul_pos cj qp) (pow_pos qp _) (by
      rw [b.2.2.2,mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤f)])
    ⟨f-1,pow_dvd_pow_of_dvd (dvd_mul_left _ _) _⟩ low
  have ic := ci.trans (Nat.le_mul_of_pos_right A cj)
  rw [a.2.2.2,prod_Ico_succ_top ij.le,pow_succ' (2*_ ),pow_mul]
  exact Nat.mul_le_mul (by exact ic.trans (Nat.le_mul_of_pos_left _ (by decide)))
    (Nat.pow_le_pow_left bp _)

#print axioms pair
end Shift
end
end SigmaVojta

/-! A height bound from two unequal integers whose product has many repeated factors. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Shift


theorem difference :
    ∃ C : ℕ, 0<C ∧ ∀ A B t x Y : ℕ, 0<A → 0<B → A≠B →
      A≤B+Y → B≤A+Y → 0<t → 0<x → A*B=t*x → (∃ j : ℕ, x ∣ t^j) →
      (min A B)^4≤Y*x^3 → A≤2*(81*Y)^C := by
  obtain ⟨C,cp,w⟩ := control 1
  refine ⟨C,cp,?_⟩
  intro A B t x Y ap bp ne h k tp xp eq cv big
  let a := min A B
  let b := max A B
  have pa : 0<a := lt_min ap bp
  have ab : a<b := by unfold a b; omega
  have ba : b≤a+Y := by unfold a b; omega
  let D := 2*(b-a)-1
  have dp : 0<D := by unfold D; omega
  have hs : (2*a+1)+D=2*b := by unfold D; omega
  have prod : a*b=t*x := by
    unfold a b
    rcases le_total A B with h'|h' <;> simp [h',eq,mul_comm]
  have v : 1*(2*a+1)^(1+1)+D*(2*a+1)=4*t*x+1*(2*a+1)+D := by
    linear_combination 2*a*hs + 4*prod
  have lc : ∃ j : ℕ, x ∣ (4*t)^j := by
    obtain ⟨j,hj⟩ := cv
    exact ⟨j,hj.trans (pow_dvd_pow_of_dvd (dvd_mul_left _ _) _)⟩
  have bc : (2*a+1)^4≤81*Y*x^3 := by
    calc
      _ ≤ (3*a)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 81*a^4 := by ring
      _ ≤ 81*(Y*x^3) := Nat.mul_le_mul_left _ big
      _ = _ := by ring
  have up := w (2*a+1) 1 D (4*t) x (81*Y) (by omega) (by decide) (by omega) (by omega)
    xp (by omega) (by omega) (by omega) v lc bc le_rfl
  have sy := Nat.le_self_pow cp.ne' (81*Y)
  have am : A≤b := le_max_left _ _
  omega

#print axioms difference
end Shift
end
end SigmaVojta

/-! Collecting the prime supports of two translated powers. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Shift


def cost (B p : ℕ) := (2*B)^9*p^4

lemma support {e p M P t x : ℕ} (cv : ∃ j : ℕ, x ∣ t^j) :
    ∃ k : ℕ, p^e*x ∣ (P*p*((p-1)*M*t))^k := by
  obtain ⟨j,hj⟩ := cv
  refine ⟨e+j,?_⟩
  rw [mul_pow]
  refine mul_dvd_mul ((pow_dvd_pow _ (Nat.le_add_right e j)).trans
      (pow_dvd_pow_of_dvd (dvd_mul_left _ _) _)) ?_
  exact (hj.trans (pow_dvd_pow _ (Nat.le_add_left j e))).trans
    (pow_dvd_pow_of_dvd (dvd_mul_left _ _) _)

lemma small_side {p e P M w B x : ℕ} (xp : 0<x)
    (pb : P≤B^2) (st : p^e≤M*w) (h : M*w≤B*x^2) :
    (P*p^(e+1))^4 ≤ cost B p * (p^e*x)^3 := by
  have b := (st.trans h).trans (Nat.mul_le_mul_left B
    (Nat.pow_le_pow_right xp (by decide : 2≤3)))
  calc
    _ = P^4*p^4*(p^e)^3*p^e := by rw [pow_succ]; ring
    _ ≤ (B^2)^4*p^4*(p^e)^3*(B*x^3) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left pb 4))) b
    _ = B^9*p^4*(p^e*x)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (by omega : B≤2*B) 9))

lemma near {p e P M D w B : ℕ} (pp : 1<p) (bp : 0<B) (pb : P≤B^2) (db : D≤2*B^3)
    (key : P*p^(e+1)+D*p=(p-1)*M*w+P*p+D) :
    P*p^(e+1)≤(p-1)*M*w+cost B p ∧ (p-1)*M*w≤P*p^(e+1)+cost B p := by
  have p3 := pb.trans (Nat.pow_le_pow_right bp (by decide : 2≤3))
  have h : 3*B^3*p ≤ cost B p := by
    unfold cost
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right bp (by decide)))
      (Nat.le_self_pow (by decide) p)
  have a := Nat.mul_le_mul_right p p3
  have b := Nat.mul_le_mul_right p db
  have c := Nat.le_mul_of_pos_right D (show 0<p by omega)
  constructor <;> nlinarith only [key,h,a,b,c,Nat.zero_le (P*p),Nat.zero_le (D*p),Nat.zero_le D,
    Nat.zero_le (B^3*p)]

#print axioms near
#print axioms small_side
end Shift
end
end SigmaVojta

/-! For a large exponent the loss depending on the base can be absorbed. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Shift


lemma absorb {p B C e : ℕ} (pp : 0<p) (bp : 0<B) (ce : 8*C ≤ e)
    (up : p^e ≤ 2*(81*cost B p)^C) :
    p^e ≤ (2*B)^((16*C+1)*2) := by
  have b2 : 2≤2*B := by omega
  have ub : 81*cost B p ≤ (2*B)^16*p^4 := by
    unfold cost
    rw [show (16:ℕ)=7+9 by decide,pow_add,←mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (le_trans (by decide) (Nat.pow_le_pow_left b2 7)))
  have d : p^e ≤ (2*B)^(16*C+1)*p^(4*C) := by
    apply up.trans
    apply (Nat.mul_le_mul b2 (Nat.pow_le_pow_left ub C)).trans
    rw [mul_pow (_^16),pow_succ' (2*B) (16*C),pow_mul,pow_mul]
    exact le_of_eq (by ring)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pp e)
  calc
    p^e*p^e = (p^e)^2 := (sq _).symm
    _ ≤ _ := Nat.pow_le_pow_left d _
    _ = (2*B)^((16*C+1)*2)*p^(8*C) := by
      rw [mul_pow (_^(_+1)),←pow_mul,←pow_mul,show 4*C*2=8*C by omega]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pp ce)

theorem large :
    ∃ E C : ℕ, 0<E ∧ 0<C ∧ ∀ e p w A M P Q Z B x t : ℕ, E≤e →
    p.Prime → Arc (σ 1 (p^e)) w A M P Q Z →
    A ≤ B → 0<t → 0<x → w=t*x → (∃ j : ℕ, x ∣ t^j) →
    M*w≤B*x^2 → P*p^(e+1)≠(p-1)*M*w →
    p^e ≤ (2*B)^C := by
  obtain ⟨C,cp,d⟩ := difference
  refine ⟨8*C,(16*C+1)*2,by omega,by omega,?_⟩
  intro e p w A M P Q Z B x t ce pr a ba tp xp wx cv sm ne
  let D := P+Z-Q
  have lo := a.lo
  have qp := a.qp
  have pp := pr.one_lt
  have mp := a.mp
  have mb := a.mb.trans ba
  have pb := a.pb.trans (Nat.pow_le_pow_left ba 2)
  have bp : 0<B := by omega
  have pos : 0<P := by omega
  have le : B^2 ≤ B^3 := Nat.pow_le_pow_right bp (by decide)
  have zb : Z≤B^3 := a.zb.trans ((Nat.mul_le_mul pb mb).trans_eq (pow_succ B 2).symm)
  have hd : D+Q=P+Z := by unfold D; omega
  have db : D ≤ 2*B^3 := by omega
  have key := a.identity pr hd
  obtain ⟨left,right⟩ := near pp bp pb db key
  have b := small_side xp pb (a.base pr (by omega)) sm
  have wp : 0<w := wx.symm ▸ Nat.mul_pos tp xp
  have lp : 0<p-1 := by omega
  have est := d (P*p^(e+1)) ((p-1)*M*w) (P*p*((p-1)*M*t)) (p^e*x)
    (cost B p) (by positivity) (by positivity) ne left right (by positivity)
    (by positivity) (by rw [wx,pow_succ]; ring) (support cv)
    ((Nat.pow_le_pow_left (min_le_left _ _) 4).trans b)
  exact absorb pr.pos bp ce ((Nat.pow_le_pow_right pr.pos (Nat.le_succ e)).trans
    ((Nat.le_mul_of_pos_left _ pos).trans est))

#print axioms large
end Shift
end
end SigmaVojta

/-! Uniformity in the exponent outside an exact equality of two terms. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Shift


theorem all_exponents :
    ∃ C : ℕ, 0<C ∧ ∀ e p w A M P Q Z B x t : ℕ, 2≤e →
    p.Prime → Arc (σ 1 (p^e)) w A M P Q Z →
    A≤B → 0<t → 0<x → w=t*x → (∃ j : ℕ, x ∣ t^j) →
    ((3≤e ∧ M*w≤B*x^2) ∨ (M*w)^2 ≤ B^2*x^3) →
    (P*p^(e+1)=(p-1)*M*w → p^e≤B) →
    p^e ≤ (2*B)^C := by
  obtain ⟨E,L,_,lp,hi⟩ := large
  choose f _ low using fun d : ℕ => endpoints (d+2) (by omega)
  let U := (range E).sup (fun d => f d*(d+2))
  let C := max U L
  have lc : L≤C := le_max_right _ _
  have cp := lt_of_lt_of_le lp lc
  refine ⟨C,cp,?_⟩
  intro e p w A M P Q Z B x t ep pr a ba tp xp wx cv big hyp
  have bp : 0<B := a.mp.trans_le (a.mb.trans ba)
  have bp2 : 0<2*B := by omega
  by_cases high : E≤e
  · by_cases eq : P*p^(e+1)=(p-1)*M*w
    · exact (hyp eq).trans ((show B≤2*B by omega).trans (Nat.le_self_pow cp.ne' _))
    have sm : M*w≤B*x^2 := by
      rcases big with b|b
      · exact b.2
      apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
      rw [mul_pow B,←pow_mul]
      exact b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp (by decide)))
    exact (hi _ _ _ _ _ _ _ _ _ _ _ high pr a ba tp xp wx cv sm eq).trans
      (Nat.pow_le_pow_right bp2 lc)
  obtain ⟨d,ed⟩ : ∃ d, e=d+2 := ⟨e-2,by omega⟩
  subst e
  have le : f d*(d+2)≤U := le_sup (f:=fun j => f j*(j+2)) (mem_range.mpr (by omega : d<E))
  have w0 := low d _ _ _ _ _ _ _ _ _ _ pr a ba tp xp wx cv big
  apply (Nat.pow_le_pow_left w0 (d+2)).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right bp2 (le.trans (le_max_left _ _))

theorem odd_run {x c : ℕ → ℕ} {i j p e : ℕ} (step : ∀ n, x (n+1)+1=σ 1 (x n))
    (a : PowerRow (x i) (c i) p e) (ij : i<j)
    (odd : ∀ l, i≤l → l<j → Odd (σ 1 (c l)))
    (rows : ∀ l, i<l → l<j → SimpleRow (x l) (c l)) :
    ∃ M P Q Z, Odd P ∧ Arc (σ 1 (p^e)) (x j) (∏ l ∈ Ico i j, c l) M P Q Z := by
  induction j, ij using Nat.le_induction with
  | base =>
    rw [prod_Ico_succ_top le_rfl, Ico_self, prod_empty, one_mul]
    obtain ⟨hc,_,co,v⟩ := a
    exact ⟨_,_,_,_,odd i le_rfl (by omega),begin_at hc co (v ▸ step i)⟩
  | succ n hn ih =>
    obtain ⟨M,P,Q,Z,op,h⟩ := ih (fun l il ln => odd l il (by omega)) (fun l il ln => rows l il (by omega))
    obtain ⟨hc,t,pr,co,eq⟩ := rows n hn (by omega)
    rw [prod_Ico_succ_top (by omega)]
    exact ⟨_,_,_,_,op.mul (odd n (by omega) (by omega)),h.next hc pr co eq (step n)⟩



theorem separated {P p Z M w : ℕ} (o : Odd P) (pp : Odd p) :
    P*p^Z≠(p-1)*M*w := by
  have a := Nat.odd_iff.mp pp
  have b := Nat.odd_iff.mp (o.mul (pp.pow (n:=Z)))
  have e : Even (p-1) := Nat.even_iff.mpr (by omega)
  have u := Nat.even_iff.mp ((e.mul_right M).mul_right w)
  omega

#print axioms all_exponents
#print axioms odd_run
#print axioms separated
end Shift
end
end SigmaVojta

/-! Two prime powers with no exponent cap for distinct bases or square cofactors. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Shift


-- Source: https://github.com/lefttosolve2/open-math-agents/pull/272821
theorem odd_sigma_of_two_power (e : ℕ) : σ 1 (2 ^ e) + 1 = 2 ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (e+1)]
    omega

theorem even_step_square {t : ℕ} (ht : 0 < t) : Even (σ 1 (t^2) - 1) := by
  have hn := (pow_pos ht 2).ne'
  have hs : ((σ 1 (t^2) : ℕ) : ZMod 2) = 1 := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn, Nat.cast_prod]
    apply Finset.prod_eq_one
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases h2 : p = 2
    · subst p
      simp only [mul_one, ← sigma_one_apply_prime_pow Nat.prime_two]
      rw [← ZMod.natCast_mod _ 2]
      have h := odd_sigma_of_two_power ((t^2).factorization 2)
      have he : 2 ∣ 2 ^ ((t^2).factorization 2+1) := dvd_pow_self 2 (by omega)
      rw [show σ 1 (2^((t^2).factorization 2)) % 2 = 1 by omega]
      rfl
    · have hodd := hpr.eq_two_or_odd.resolve_left h2
      have hc : (p : ZMod 2) = 1 := by rw [← ZMod.natCast_mod p 2, hodd]; rfl
      simp [hc, Nat.factorization_pow, show (2 : ZMod 2) = 0 by decide]
  have hmod : σ 1 (t^2) % 2 = 1 := (ZMod.natCast_eq_natCast_iff (σ 1 (t^2)) 1 2).mp hs
  exact ⟨(σ 1 (t^2)) / 2, by omega⟩

lemma sigma_odd {a : ℕ} (ap : 0<a) (sq : IsSquare a) : Odd (σ 1 a) := by
  obtain ⟨u,hu⟩ := sq
  rw [←pow_two] at hu
  subst a
  have t := even_step_square (show 0<u by nlinarith)
  have s := sigma_pos 1 _ ap.ne'
  exact Nat.odd_iff.mpr (by have := Nat.even_iff.mp t; omega)


lemma cancel {p q e f P M m : ℕ} (pr : p.Prime) (qr : q.Prime) (ne : p≠q)
    (eq : P*p^(e+1)=(p-1)*M*(m*q^f)) (mp : 0<M) (cp : 0 < m) : p^e≤M*m := by
  have d : p^e ∣ P*p^(e+1) := dvd_mul_of_dvd_right (pow_dvd_pow p (Nat.le_succ e)) _
  rw [eq,mul_assoc,←mul_assoc M] at d
  have a : p.Coprime (p-1) := (Nat.coprime_self_sub_right pr.pos).mpr (Nat.coprime_one_right _)
  have r := ((Nat.coprime_primes pr qr).mpr ne).pow e f
  exact Nat.le_of_dvd (Nat.mul_pos mp cp) (r.dvd_of_dvd_mul_right
    ((a.pow_left e).dvd_of_dvd_mul_left d))

theorem pair_absolute :
    ∃ C : ℕ, 0<C ∧ ∀ x c : ℕ → ℕ, (∀ n, x (n+1)+1=σ 1 (x n)) →
    ∀ i j p q e f, i<j → 2≤e → 2≤f → 5≤e+f →
    PowerRow (x i) (c i) p e → PowerRow (x j) (c j) q f →
    (∀ l, i<l → l<j → SimpleRow (x l) (c l)) →
    (p≠q ∨ (Odd p ∧ ∀ l, i≤l → l<j → IsSquare (c l))) →
    x i ≤ (2*(∏ l ∈ Ico i (j+1), c l))^C := by
  obtain ⟨C,_,h⟩ := all_exponents
  refine ⟨C+1,by omega,?_⟩
  intro x c step i j p q e f ij ep f2 ef a b rows sep
  have exists_arc : ∃ M P Q Z, Arc (σ 1 (p^e)) (x j) (∏ l ∈ Ico i j, c l) M P Q Z ∧
      (p≠q ∨ Odd p ∧ Odd P) := by
    rcases sep with ne|⟨op,sq⟩
    · obtain ⟨M,P,Q,Z,t⟩ := run step a ij rows
      exact ⟨_,_,_,_,t,.inl ne⟩
    have odd : ∀ l, i≤l → l<j → Odd (σ 1 (c l)) := by
      intro l il lj
      apply sigma_odd _ (sq l il lj)
      rcases il.eq_or_lt with eq|lt
      · rw [←eq]; exact Nat.zero_lt_of_lt a.1
      exact Nat.zero_lt_of_lt (rows l lt lj).1
    obtain ⟨M,P,Q,Z,hp,t⟩ := odd_run step a ij odd rows
    exact ⟨_,_,_,_,t,.inr ⟨op,hp⟩⟩
  obtain ⟨M,P,Q,Z,t,v⟩ := exists_arc
  let A := ∏ l ∈ Ico i j, c l
  have cj := Nat.zero_lt_of_lt b.1
  have ci : c i ≤ A := by
    unfold A
    rw [prod_eq_prod_Ico_succ_bot ij]
    apply Nat.le_mul_of_pos_right
    exact prod_pos fun l hl => Nat.zero_lt_of_lt
      (rows l (mem_Ico.mp hl).1 (mem_Ico.mp hl).2).1
  have qp := b.2.1.pos
  have low := arc_pair t qp b.2.2.2 f2 (by omega)
  have bp := h e p _ A _ _ _ _ (A*c j) (q^(f-1)) (c j*q) ep a.2.1 t
    (Nat.le_mul_of_pos_right _ cj) (Nat.mul_pos cj qp) (pow_pos qp _) (by
      rw [b.2.2.2,mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤f)])
    ⟨f-1,pow_dvd_pow_of_dvd (dvd_mul_left _ _) _⟩ low
  have r := bp (by
    intro he
    rcases v with ne|⟨op,oc⟩
    · rw [b.2.2.2] at he
      exact (cancel a.2.1 b.2.1 ne he t.mp cj).trans (Nat.mul_le_mul_right _ t.mb)
    exact absurd he (separated oc op))
  have ic := ci.trans (Nat.le_mul_of_pos_right A cj)
  rw [a.2.2.2,prod_Ico_succ_top ij.le,pow_succ' (2*_ )]
  exact Nat.mul_le_mul (by exact ic.trans (Nat.le_mul_of_pos_left _ (by decide)))
    r


#print axioms pair_absolute
end Shift
end
end SigmaVojta

/-! The second square root may grow as slowly as the square root of the middle variable. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open Real (log)

namespace Sparse

theorem impossible {u : Ultrafilter ℕ} {L : ℕ → ℝ} (hl : Tendsto L u atTop)
    {y x z t r : ℕ → ℤ} {q : ℕ → Param → ℤ}
    (s : ∀ i, Pair (y i) (x i) (z i) (t i) (r i) (q i))
    (smallC : ∀ i k, height (rational (q i) k) ≤ L i)
    (big : ∀ C : ℝ, ∀ᶠ i in u, C * L i < log (y i:ℝ))
    (prod : ∀ i, (3/2)*log (y i:ℝ) ≤ log (x i:ℝ) + log (z i:ℝ) + L i) :
    False := by
  let Y i := (y i:ℚ)
  let Q i := rational (q i)
  let H i := log (y i:ℝ)
  have l1 : ∀ᶠ i in u, L i ≤ H i := (big 1).mono fun i h => by simpa [H] using h.le
  have hh : Tendsto H u atTop := tendsto_atTop_mono' _ l1 hl
  have eq (i) : height (Y i)=H i := log_of_int (s i).middle.ne'
  have yl : liftQ u Y ∉ small hl := by
    intro a0
    obtain ⟨C,h⟩ := mk_mem_bddHeight.mp a0
    obtain ⟨i,m,n⟩ := (h.and (big C)).exists
    exact n.not_ge ((eq i).symm.le.trans m)
  have yh : liftQ u Y ∈ small hh :=
    mk_mem_bddHeight.mpr ⟨1,.of_forall fun i => by rw [one_mul,eq]⟩
  have cl (k) : liftQ u (fun i => Q i k) ∈ small hl :=
    mk_mem_bddHeight.mpr ⟨1,.of_forall fun i => by rw [one_mul]; exact smallC i k⟩
  have ch (k) : liftQ u (fun i => Q i k) ∈ small hh :=
    mk_mem_bddHeight.mpr ⟨1,l1.mono fun i h => by rw [one_mul]; exact (smallC i k).trans h⟩
  obtain ⟨I,_,m,h⟩ := upper hl hh yl yh cl ch (fun i => (s i).pn) (fun i => (s i).sn)
    (by norm_num : (0:ℝ)<1/4)
  obtain ⟨D0,hD⟩ := mk_mem_bddHeight.mp (losses_small (q:=q) hl cl)
  obtain ⟨i,b0,c0,d0,e0⟩ :=
    (h.and (hD.and ((big (4*D0+8)).and (hl.eventually (eventually_ge_atTop (charge ℚ ℚ)))))).exists
  obtain ⟨sel,lo⟩ := (s i).lower m
  have hi := lo.trans (b0 sel)
  rw [log_of_int (s i).lnz] at c0
  unfold H at hi
  linarith only [hi,c0,d0,e0,prod i]

theorem uniform_log :
    ∃ C : ℕ, ∀ y x z t r q, Pair y x z t r q → ∀ L : ℝ, 1 ≤ L →
      (∀ k, height (rational q k) ≤ L) →
      (3/2)*log (y:ℝ) ≤ log (x:ℝ)+log (z:ℝ)+L →
      log (y:ℝ) ≤ C*L := by
  by_contra! fail
  choose y x z t r q s B hb hc hprod high using fun n : ℕ => fail ((n+1)^2)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let L := fun i : ℕ => ((i:ℝ)+1)*B i
  have tl : Tendsto Nat.cast u (atTop : Filter ℝ) :=
    tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)
  have bl (i : ℕ) : B i ≤ L i := by
    have := hb i
    unfold L
    nlinarith [show 0 ≤ (i:ℝ) by positivity]
  have hl : Tendsto L u atTop := by
    apply tendsto_atTop_mono _ tl
    intro i
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (hb i))
  apply impossible hl s (fun i k => (hc i k).trans (bl i)) _
    (fun i => (hprod i).trans (by gcongr; exact bl i))
  intro C
  filter_upwards [tl.eventually (eventually_ge_atTop C)] with i hi
  apply lt_of_le_of_lt _ (high i)
  have bp : 0 < B i := lt_of_lt_of_le zero_lt_one (hb i)
  dsimp [L]
  push_cast
  rw [←mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hi.trans (le_add_of_nonneg_right zero_le_one)) (by positivity)) bp.le

theorem uniform :
    ∃ C : ℕ, 0<C ∧ ∀ y x z t r q, Pair y x z t r q → ∀ B : ℤ, 4 ≤ B →
      (∀ k, |q k| ≤ B) → y^2 ≤ B*x^2 → y^2 ≤ B*(z^2)^2 → y ≤ B^C := by
  obtain ⟨C,w⟩ := uniform_log
  refine ⟨C+1,Nat.succ_pos _,?_⟩
  intro y x z t r q s B b4 hc p1 p2
  have bp : 0<B := by omega
  have lb := log_scale b4
  have cost (k : Param) : height (rational q k) ≤ log (B:ℝ) := by
    rw [rational,log_of_int (s.qn _),←Real.log_abs]
    exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast s.qn k)) (by exact_mod_cast hc k)
  have v := roots_log (pow_pos s.right 2) s.middle bp p2
  rw [Int.cast_pow,Real.log_pow] at v
  norm_num at v
  have h := w y x z t r q s _ lb cost (by
    linarith only [lb,roots_log s.left s.middle bp p1,v])
  have yp : 0<(y:ℝ) := by exact_mod_cast s.middle
  have up : log (y:ℝ) ≤ log ((B:ℝ)^(C+1)) := by
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one]
    linarith only [h,lb]
  exact_mod_cast (Real.log_le_log_iff yp (by positivity)).mp up


#print axioms uniform
end Sparse
end
end SigmaVojta

/-! The coefficient multiplying the final square may be arbitrarily large. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Sparse


theorem loose :
    ∃ C : ℕ, 0<C ∧ ∀ x y z B V R S W : ℤ, transition x y B → 0<z → 0<V →
    0<S → 3*S≤R → 0≤W → R≤B → S≤B → W≤B →
    V*z^2+S=R*(y^2+y+1)+W → y^2≤8*B*(z^2)^2 → y ≤ (8*B)^C := by
  obtain ⟨C,cp,w⟩ := uniform
  refine ⟨C,cp,?_⟩
  intro x y z B V R S W e zp2 vp sp lo2 wp rb sb wb eq2 ez
  have ex := e.right
  obtain ⟨xp,yp,U,P,Q,Z,up,qp,lo,zp,ub,pb,qb,zb,eq⟩ := e
  have h := build_pair (x:=2*x+1) (y:=y) (z:=z) (t:=P) (r:=V)
    (A:=4*U) (B:=4*Q-4*Z-3*P) (C:=R) (D:=R+W-S)
    yp (by omega) zp2 (by omega) vp (by omega) (by omega) (by omega) (by omega)
    (by linear_combination 4*eq) (by linear_combination -eq2)
  apply w _ _ _ _ _ _ h _ (by omega) _ ex ez
  intro k
  cases k <;> rw [label,abs_le] <;> omega


def LargeSquare (w : ℕ) := ∃ v z : ℕ, 0<v ∧ 0<z ∧ w=v*z^2 ∧ w≤(z^2)^2

theorem stop :
    ∃ C : ℕ, 0<C ∧ ∀ x y T A w M R S W : ℕ, Link x y (T^3) →
    Half y w A M R S W → A≤T → LargeSquare w → y≤(8*T^3)^C := by
  obtain ⟨C,cp,h⟩ := loose
  refine ⟨C,cp,?_⟩
  intro x y T A w M R S W u b at' d
  obtain ⟨v,z,vp,zp,val,le⟩ := d
  have mb := b.mb.trans at'
  have mp := b.mp
  have tp := mp.trans_le mb
  have rb := b.pb.trans (Nat.pow_le_pow_left at' 2)
  have r3 := rb.trans (Nat.pow_le_pow_right tp (by decide : 2≤3))
  have w3 : W≤T^3 := b.zb.trans ((Nat.mul_le_mul rb mb).trans_eq (pow_succ T 2).symm)
  have lo := b.lo
  have eq := b.eqn
  have sp := b.qp
  have yi : y^2≤M*w := by nlinarith [Nat.le_mul_of_pos_left (y^2+y+1) (by omega : 0<R)]
  have m3 := mb.trans (Nat.le_self_pow (by decide : 3≠0) T)
  have ub := yi.trans (Nat.mul_le_mul (show M≤8*T^3 by omega) le)
  rw [val,←mul_assoc] at eq
  exact_mod_cast h _ _ z _ (↑(M*v)) R S W u.cast (by omega) (by exact_mod_cast Nat.mul_pos mp vp)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast eq) (by exact_mod_cast ub)

#print axioms stop
end Sparse
end
end SigmaVojta

/-! Two factorizations of a powerful number. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Sparse


def Powerful (w : ℕ) : Prop := 0<w ∧ ∀ p ∈ w.primeFactors, 2≤w.factorization p

def Factor (w : ℕ) : Prop := ∃ a b : ℕ, 0<a ∧ 0<b ∧ w=a*b ∧ a≤b ∧ ∃ j : ℕ, b ∣ a^j

lemma Factor.mul {m n : ℕ} (a : Factor m) (b : Factor n) : Factor (m*n) := by
  obtain ⟨p,x,pp,xp,rfl,px,i,hi⟩ := a
  obtain ⟨q,y,qp,yp,rfl,qy,j,hj⟩ := b
  refine ⟨p*q,x*y,Nat.mul_pos pp qp,Nat.mul_pos xp yp,by ring,
    Nat.mul_le_mul px qy,i+j,?_⟩
  rw [mul_pow]
  exact mul_dvd_mul (hi.trans (pow_dvd_pow p (by omega))) (hj.trans (pow_dvd_pow q (by omega)))

lemma LargeSquare.mul {m n : ℕ} (a : LargeSquare m) (b : LargeSquare n) :
    LargeSquare (m*n) := by
  obtain ⟨p,x,pp,xp,rfl,h⟩ := a
  obtain ⟨q,y,qp,yp,rfl,g⟩ := b
  refine ⟨p*q,x*y,Nat.mul_pos pp qp,Nat.mul_pos xp yp,by ring,?_⟩
  exact (Nat.mul_le_mul h g).trans_eq (by ring)

lemma power_factor {p e : ℕ} (pp : 0<p) (ep : 2≤e) :
    Factor (p^e) ∧ LargeSquare (p^e) := by
  constructor
  · refine ⟨p,p^(e-1),pp,pow_pos pp _,?_,Nat.le_self_pow (by omega) p,e-1,dvd_refl _⟩
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤e)]
  refine ⟨p^(e%2),p^(e/2),pow_pos pp _,pow_pos pp _,?_,?_⟩
  · rw [←pow_mul,←pow_add,show e%2+e/2*2=e by omega]
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right pp (by omega)

lemma Powerful.parts {w : ℕ} (h : Powerful w) : Factor w ∧ LargeSquare w := by
  rw [Nat.prod_primeFactors_pow_factorization h.1.ne']
  refine prod_induction _ (fun v => Factor v ∧ LargeSquare v) ?_ ?_ ?_
  · exact fun _ _ a b => ⟨a.1.mul b.1,a.2.mul b.2⟩
  · exact ⟨⟨1,1,one_pos,one_pos,rfl,le_rfl,0,dvd_refl _⟩,1,1,one_pos,one_pos,rfl,le_rfl⟩
  exact fun p hp => power_factor (Nat.prime_of_mem_primeFactors hp).pos (h.2 p hp)

#print axioms Powerful.parts
end Sparse
end
end SigmaVojta

/-! A terminal powerful value with no cofactor or factor-count restriction. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Sparse


open Shift

theorem square_stop :
    ∃ C : ℕ, 0<C ∧ ∀ x c : ℕ → ℕ, (∀ n, x (n+1)+1=σ 1 (x n)) →
    ∀ i j k p q, i<j → j<k →
    SquareRow (x i) (c i) p → SquareRow (x j) (c j) q → LargeSquare (x k) →
    (∀ l, i<l → l<k → l≠j → SimpleRow (x l) (c l)) →
    x j ≤ (2*(∏ l ∈ Ico i k, c l))^C := by
  obtain ⟨C,_,bound⟩ := stop
  refine ⟨3*C*2+1,by omega,?_⟩
  intro x c step i j k p q ij jk a b d rows
  let T := ∏ l ∈ Ico i k, c l
  have good : ∀ l ∈ Ico i k, 1≤c l := by
    intro l hl
    obtain ⟨il,lk⟩ := mem_Ico.mp hl
    by_cases ei : l=i
    · exact ei.symm ▸ a.1.le
    by_cases ej : l=j
    · exact ej.symm ▸ b.1.le
    exact (rows l (by omega) (by omega) ej).1.le
  have sm : ∀ u v, i≤u → v≤k → (∏ l ∈ Ico u v, c l) ≤ T := by
    intro u v iu vk
    apply prod_le_prod_of_subset_of_one_le _ (fun l hl _ => good l hl)
    intro l h
    exact mem_Ico.mpr ⟨iu.trans (mem_Ico.mp h).1,(mem_Ico.mp h).2.trans_le vk⟩
  have cj : c j ≤ T := by
    simpa using sm j (j+1) ij.le (by omega)
  have u := span_link step ij a b (fun l hl h => rows l hl (by omega) h.ne)
    (sm i (j+1) le_rfl (by omega))
  obtain ⟨M,R,S,W,h⟩ := follow step b jk (fun l hl h => rows l (by omega) h hl.ne')
  have qt := bound _ _ T _ _ _ _ _ _ u h (sm j k ij.le le_rfl) d
  change x j ≤ (2*T)^(3*C*2+1)
  rw [b.2.2.2,pow_succ' (2*T),pow_mul,pow_mul,
      show (2*T)^3=8*T^3 by ring]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left qt 2)


theorem high_stop :
    ∃ C : ℕ, 0<C ∧ ∀ x c : ℕ → ℕ, (∀ n, x (n+1)+1=σ 1 (x n)) →
    ∀ i j p e, i<j → 3≤e → Odd p → PowerRow (x i) (c i) p e →
    (∀ l, i≤l → l<j → IsSquare (c l)) →
    (∀ l, i<l → l<j → SimpleRow (x l) (c l)) →
    Powerful (x j) → x i ≤ (2*(∏ l ∈ Ico i j, c l))^C := by
  obtain ⟨C,_,h⟩ := all_exponents
  refine ⟨C+1,by omega,?_⟩
  intro x c step i j p e ij ep op a sq rows last
  have odd : ∀ l, i≤l → l<j → Odd (σ 1 (c l)) := by
    intro l il lj
    apply sigma_odd _ (sq l il lj)
    rcases il.eq_or_lt with eq|lt
    · rw [←eq]; exact Nat.zero_lt_of_lt a.1
    exact Nat.zero_lt_of_lt (rows l lt lj).1
  obtain ⟨M,P,Q,Z,hp,r⟩ := odd_run step a ij odd rows
  let A := ∏ l ∈ Ico i j, c l
  have ci : c i ≤ A := by
    unfold A
    rw [prod_eq_prod_Ico_succ_bot ij]
    apply Nat.le_mul_of_pos_right
    exact prod_pos fun l hl => Nat.zero_lt_of_lt
      (rows l (mem_Ico.mp hl).1 (mem_Ico.mp hl).2).1
  obtain ⟨t,y,tp,yp,eq,le,cover⟩ := last.parts.1
  have big : M*x j ≤ A*y^2 := by
    rw [eq,pow_two]
    exact Nat.mul_le_mul r.mb (Nat.mul_le_mul_right _ le)
  have b := h e p _ A _ _ _ _ A y t (by omega) a.2.1 r le_rfl tp yp eq cover
    (.inl ⟨ep,big⟩) (fun eq => absurd eq (separated hp op))
  rw [a.2.2.2,pow_succ' (2*_)]
  exact Nat.mul_le_mul (ci.trans (Nat.le_mul_of_pos_left _ (by decide))) b

#print axioms square_stop
#print axioms high_stop
end Sparse
end
end SigmaVojta

/-! A bound through the third powerful term, omitting the entire last factorization. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Sparse


theorem three :
    ∃ C : ℕ, 0<C ∧ ∀ x c : ℕ → ℕ, (∀ n, x (n+1)+1=σ 1 (x n)) →
    ∀ i j k p q e f, i<j → j<k → x i≤x j → 2≤e → 2≤f →
    PowerRow (x i) (c i) p e → PowerRow (x j) (c j) q f →
    (∀ l, i<l → l<k → l≠j → SimpleRow (x l) (c l)) →
    (p≠q ∨ (Odd p ∧ ∀ l, i≤l → l<j → IsSquare (c l)) ∨ (e=2 ∧ f=2)) →
    Powerful (x k) → x i ≤ (2*(∏ l ∈ Ico i k, c l))^C := by
  obtain ⟨S,sp,s⟩ := square_stop
  obtain ⟨D,_,d⟩ := Shift.pair_absolute
  refine ⟨max S D,lt_of_lt_of_le sp (le_max_left _ _),?_⟩
  intro x c step i j k p q e f ij jk le ep fp a b rows split last
  have pos : ∀ l ∈ Ico i k, 0<c l := by
    intro l hl
    obtain ⟨il,lk⟩ := mem_Ico.mp hl
    by_cases eq : l=i
    · rw [eq]; exact Nat.zero_lt_of_lt a.1
    by_cases ej : l=j
    · rw [ej]; exact Nat.zero_lt_of_lt b.1
    exact Nat.zero_lt_of_lt (rows l (by omega) lk ej).1
  have tp : 0<2*(∏ l ∈ Ico i k, c l) := Nat.mul_pos (by decide) (prod_pos pos)
  by_cases low : e=2 ∧ f=2
  · obtain ⟨rfl,rfl⟩ := low
    have h := s x c step _ _ _ _ _ ij jk a b last.parts.2 rows
    exact le.trans (h.trans (Nat.pow_le_pow_right tp (le_max_left _ _)))
  have sub : (∏ l ∈ Ico i (j+1), c l) ≤ ∏ l ∈ Ico i k, c l := by
    apply prod_le_prod_of_subset_of_one_le _ (fun l hl _ => pos l hl)
    intro l hl
    exact mem_Ico.mpr ⟨(mem_Ico.mp hl).1,lt_of_lt_of_le (mem_Ico.mp hl).2 jk⟩
  have h := d x c step i j p q e f ij ep fp (by omega) a b
    (fun l il lj => rows l il (by omega) lj.ne) (by tauto)
  exact h.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 sub) _).trans
    (Nat.pow_le_pow_right tp (le_max_right _ _)))

#print axioms three
end Sparse
end
end SigmaVojta
