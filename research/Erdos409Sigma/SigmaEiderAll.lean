import SigmaAxleAll
import SigmaSoraAll

/-! Prime support forces uniform separation from every fixed rational function. Uses OpenAI Math revision 0a7d702ba75db81ba09de7600adeefcd637588c1, including relativeJacobianBound. -/

/- The two logarithmic coordinates and the charge for their prime divisors. -/

namespace SigmaEider
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Polynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {q c m p : ℕ}
variable {P : ℤ[X]} {z w : ℤ}
local notation "ι" => Int.castRingHom ℚ

def row {K : Type*} (x y : K) (j : Bool) (_ : Unit) := if j then y else x

def ratio {K : Type*} [Field K] (y z : K) (j : Bool) := if j then z/y else 1

def feeArg (q : ℕ) (z : ℤ) := q*z.natAbs

lemma price (v : FinPlace ℚ) (j : Bool) :
    penalty v.place (row (q:ℚ) (z:ℚ) j) ≤ fee (feeArg q z:ℚ) v.place := by
  apply baseline
  intro hh _
  cases j
  · exact unit_dvd v (dvd_mul_right _ _) hh
  have hu := unit_dvd v (dvd_mul_left z.natAbs q) hh
  change v.abv (z:ℚ)=1
  rcases Int.natAbs_eq z with h|h
  · rw [h,Int.cast_natCast]
    exact hu
  · rw [h,Int.cast_neg,Int.cast_natCast,map_neg_eq_map]
    exact hu

lemma support (hq : 0< q) (hm : 0< m) (he : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ z → p ∣ m) :
    rad (feeArg q z) ≤ q*m := by
  have hp : 0< q*m := by positivity
  apply Nat.le_of_dvd hp
  rw [rad,Nat.radical_dvd_iff hp.ne']
  intro p h
  have pr := Nat.prime_of_mem_primeFactors h
  refine Nat.mem_primeFactors.mpr ⟨pr,?_,hp.ne'⟩
  rcases pr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors h) with u|u
  · exact dvd_mul_of_dvd_left u _
  · exact dvd_mul_of_dvd_right (he _ pr (Int.natAbs_dvd_natAbs.mp (by simpa using u))) _

#print axioms price
#print axioms support
end
end SigmaEider

/- The common integer of an integral Bezout identity pays for all finite places. -/

namespace SigmaEider
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Polynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {q c m p : ℕ}
variable {P : ℤ[X]} {z w : ℤ}
local notation "ι" => Int.castRingHom ℚ

def Pays (z w : ℤ) (c : ℕ) : Prop := ∃ a b : ℤ, a*z+b*w=c

lemma Pays.bound (h : Pays z w c) (v : FinPlace ℚ) :
    v.abv (c:ℚ) ≤ max (v.abv (z:ℚ)) (v.abv (w:ℚ)) := by
  obtain ⟨a,b,he⟩ := h
  have hh : (a:ℚ)*z+b*w=(c:ℚ) := by exact_mod_cast he
  rw [←hh]
  apply (v.isNonarchimedean ..).trans
  rw [map_mul,map_mul]
  exact max_le_max
    (mul_le_of_le_one_left (apply_nonneg ..) (ord.unit_bound v a))
    (mul_le_of_le_one_left (apply_nonneg ..) (ord.unit_bound v b))

lemma Pays.select (h : Pays z w c) (hc : 0< c) (hz : z≠0) (hw : w≠0)
    (v : FinPlace ℚ) :
    ∃ j, log (v.abv (c:ℚ)) - log (v.abv (z:ℚ)) ≤
      log (v.abv (ratio (z:ℚ) (w:ℚ) j)) := by
  have hh := h.bound v
  have hp := v.abv.pos (show (c:ℚ)≠0 by positivity)
  rcases le_max_iff.mp hh with hl|hl
  · refine ⟨false,?_⟩
    simp only [ratio,Bool.false_eq_true,ite_false,map_one,Real.log_one]
    exact sub_nonpos.mpr (Real.log_le_log hp hl)
  · refine ⟨true,?_⟩
    simp only [ratio,ite_true,map_div₀]
    rw [Real.log_div (v.abv.pos (by exact_mod_cast hw : (w:ℚ)≠0)).ne'
      (v.abv.pos (by exact_mod_cast hz : (z:ℚ)≠0)).ne']
    linarith [Real.log_le_log hp hl]

def profit (q c : ℕ) (z : ℤ) (v : Place ℚ) :=
  arch v (log (z:ℝ)-log (c:ℝ)) - log (v.abv (z:ℚ)) + log (v.abv (c:ℚ)) -
    fee (feeArg q z:ℚ) v

lemma choice (h : Pays z w c) (hc : 0< c) (hz : z≠0) (hw : w≠0)
    (q : ℕ) (v : Place ℚ) :
    ∃ j, profit q c z v ≤ log (v.abv (ratio (z:ℚ) (w:ℚ) j)) -
      penalty v (row (q:ℚ) (z:ℚ) j) := by
  cases v with
  | inf v =>
    refine ⟨false,?_⟩
    unfold profit
    rw [arch_eq (show (Place.inf v).IsInf from rfl),inf_log,
      ← Int.cast_natCast (R:=ℚ) c,inf_log,Int.cast_natCast]
    simp only [ratio,Bool.false_eq_true,ite_false,map_one,Real.log_one]
    have hp : penalty (Place.inf v) (row (q:ℚ) (z:ℚ) false) ≤ 0 := penalty_le ..
    linarith [fee_nn (feeArg q z:ℚ) (Place.inf v)]
  | fin v =>
    obtain ⟨j,hj⟩ := h.select hc hz hw v
    refine ⟨j,?_⟩
    unfold profit
    rw [arch_eq_zero (show ¬(Place.fin v).IsInf from by intro e;cases e),Place.abv_fin]
    exact sub_le_sub (by linarith) (price v j)

#print axioms Pays.bound
#print axioms Pays.select
#print axioms choice
end
end SigmaEider

/- A one-dimensional lower bound in the relative Jacobian inequality. -/

namespace SigmaEider
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Polynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {q c m p : ℕ}
variable {P : ℤ[X]} {z w : ℤ}
local notation "ι" => Int.castRingHom ℚ

lemma row_ne {K : Type*} [Zero K] {x y : K} (hx : x≠0) (hy : y≠0) :
    ∀ j i, row x y j i≠0 := by
  intro j i
  cases j
  · exact hx
  · exact hy

def gain (q c : ℕ) (z : ℤ) :=
  log (z:ℝ) - log (c:ℝ) - log (rad (feeArg q z):ℝ)

lemma lower (h : Pays z w c) (hc : 0< c) (hz : z≠0) (hw : w≠0)
    (hq : 0< q) (L : ℝ) (a : ∀ sel : Place ℚ → Bool, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (ratio (z:ℚ) (w:ℚ) (sel v))) -
        penalty v (row (q:ℚ) (z:ℚ) (sel v))) ≤ L) :
    gain q c z ≤ L := by
  choose sel hs using choice h hc hz hw q
  have hf : 0< feeArg q z := mul_pos hq (Int.natAbs_pos.mpr hz)
  have left : HasMean (profit q c z)
      (log (z:ℝ)-log (c:ℝ)-SigmaUltralog.cost (feeArg q z:ℚ)) := by
    have ht := (((hasMean_arch (P:=Place ℚ) (log (z:ℝ)-log (c:ℝ))).sub
      (hasMean_log (z:ℚ))).add (hasMean_log (c:ℚ))).sub
      (fee_mean (by positivity : (feeArg q z:ℚ)≠0))
    rw [sub_zero,add_zero] at ht
    exact ht
  let F := row (q:ℚ) (z:ℚ)
  let J := ratio (z:ℚ) (w:ℚ)
  have hn : ∀ j i, F j i≠0 := row_ne (by positivity) (by exact_mod_cast hz)
  have right : HasMean (fun v => log (v.abv (J (sel v)))-penalty v (F (sel v)))
      (∑ᶠ v : Place ℚ, v.weight * (log (v.abv (J (sel v)))-penalty v (F (sel v)))) :=
    ⟨(finiteSupport_log J sel).sub (finiteSupport_penalty hn sel),rfl⟩
  exact (sub_le_sub_left (cost_rad hf) _).trans ((left.le right hs).trans (a sel))

lemma saving (hq : 0< q) (hc : 0< c) (hm : 0< m)
    (h : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ z → p ∣ m)
    (hz : (q:ℝ)^2≤(c:ℝ) * |(z:ℝ)|) :
    log (q:ℝ) ≤ gain q c z + 2*log (c:ℝ) + log (m:ℝ) := by
  have ht := Real.log_le_log (show (0:ℝ)<(q:ℝ)^2 by positivity) hz
  have hv : 0 < |(z:ℝ)| := pos_of_mul_pos_right
    (lt_of_lt_of_le (show (0:ℝ)<(q:ℝ)^2 by positivity) hz) (Nat.cast_nonneg c)
  rw [Real.log_pow,Real.log_mul (by positivity) hv.ne', Real.log_abs] at ht
  have hu := log_le_nat (Nat.radical_pos _) (support hq hm h)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hu
  unfold gain rad
  norm_num at ht
  linarith

#print axioms row_ne
#print axioms lower
#print axioms saving
end
end SigmaEider

/- A logarithmic basis for the rational function field in one coordinate. -/

namespace SigmaEider
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Polynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {q c m p : ℕ}
variable {P : ℤ[X]} {z w : ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {K : Type} [Field K] [CharZero K] {x : K} {b : Basis Unit K Ω[K⁄ℚ]}
variable {φ : K →+* U u} {Q : ℕ → ℕ}

lemma frame (gen : IntermediateField.adjoin ℚ {x}=⊤)
    (ai : Transcendental ℚ x) :
    ∃ b : Basis Unit K Ω[K⁄ℚ], b ()=dlog ℚ x := by
  let f : Unit → K := fun _ => x
  have he : Set.range f={x} := Set.range_const
  have hf : AlgebraicIndependent ℚ f := algebraicIndependent_unique_type_iff.mpr ai
  have full : ⊤ ≤ Submodule.span K (Set.range (dlog ℚ ∘ f)) := by
    rw [Set.range_comp,he,span_dlog_eq]
    exact (dSpan_eq_top.mpr (by rw [gen];exact top_unique (IntermediateField.le_acl _))).ge
  exact ⟨Basis.mk (li_dlog_iff.mpr hf) full,Basis.mk_apply _ _ ()⟩

lemma basic (hn : x≠0) (hb : b () = dlog ℚ x) :
    b.coord () (D ℚ K x)=x := by
  have h : D ℚ K x=x • b () := by rw [hb,dlog,smul_inv_smul₀ hn]
  simp [h,Basis.coord_apply]

lemma jacobian (hn : x≠0) (hb : b () = dlog ℚ x) (B : ℚ[X]) (j : Bool) :
    ratio (aeval x B) (x * aeval x (derivative B)) j =
      b.det (fun i => dlog ℚ (row x (aeval x B) j i)) := by
  rw [Basis.det_apply,Matrix.det_unique]
  change _ = b.coord () (dlog ℚ (row x (aeval x B) j ()))
  cases j
  · change (1:K)=b.coord () (dlog ℚ x)
    rw [←hb]
    simp [Basis.coord_apply]
  · change _ / _ = b.coord () (dlog ℚ (aeval x B))
    rw [dlog,Derivation.map_aeval,map_smul,map_smul,basic hn hb,smul_eq_mul,smul_eq_mul]
    ring

#print axioms frame
#print axioms basic
#print axioms jacobian
end
end SigmaEider

/- Evaluation in a one-variable rational model. -/

namespace SigmaEider
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Polynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {q c m p : ℕ}
variable {P : ℤ[X]} {z w : ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {K : Type} [Field K] [CharZero K] {x : K} {b : Basis Unit K Ω[K⁄ℚ]}
variable {φ : K →+* U u} {Q : ℕ → ℕ}

lemma spectral (h : φ x=N u Q) (B : ℚ[X]) :
    φ (aeval x B)=liftQ u (fun i => B.eval (Q i:ℚ)) := by
  let v := fun i => (Q i:ℚ)
  have hx : φ.toRatAlgHom x = (liftQ u).toRatAlgHom v := h
  change φ.toRatAlgHom (aeval x B)=_
  rw [← aeval_algHom_apply,hx,aeval_algHom_apply]
  apply congrArg (liftQ u)
  funext i
  let ev := Pi.evalRingHom (fun _ : ℕ => ℚ) i
  change ev.toRatAlgHom (aeval v B)=_
  rw [← aeval_algHom_apply,aeval_def,Algebra.algebraMap_self,eval₂_id]
  rfl

lemma transcend (h : φ x=N u Q) (l : Tendsto Q u atTop) :
    Transcendental ℚ x := by
  rintro ⟨B,hB,hx⟩
  have ht : Tendsto (fun i => (Q i:ℚ)) u atTop :=
    tendsto_natCast_atTop_atTop.comp l
  have hn : φ (aeval x B)≠0 := by
    rw [spectral h]
    exact mk_ne_zero.mpr (ht.eventually (B.eventually_atTop_not_isRoot hB))
  exact hn (by rw [hx,map_zero])

def value (P : ℤ[X]) (q : ℕ) := P.eval (q:ℤ)
def weight (P : ℤ[X]) (q : ℕ) := (X*derivative P).eval (q:ℤ)
def red (P : ℤ[X]) (x : K) := aeval x (P.map ι)
def blue (P : ℤ[X]) (x : K) := x*aeval x (derivative (P.map ι))

lemma real_red (h : φ x=N u Q) (P : ℤ[X]) :
    φ (red P x)=liftQ u (fun i => (value P (Q i):ℚ)) := by
  unfold red
  rw [spectral h]
  apply congrArg (liftQ u)
  funext i
  simp [value]

lemma real_blue (h : φ x=N u Q) (P : ℤ[X]) :
    φ (blue P x)=liftQ u (fun i => (weight P (Q i):ℚ)) := by
  have hu : blue P x=red (X*derivative P) x := by
    unfold red blue
    rw [Polynomial.map_mul,Polynomial.map_X,map_mul,aeval_X,derivative_map]
  rw [hu,real_red h]
  rfl

#print axioms spectral
#print axioms transcend
#print axioms real_red
#print axioms real_blue
end
end SigmaEider

/- Nonvanishing and evaluation of the two rational Jacobians. -/

namespace SigmaEider
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Polynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {q c m p : ℕ}
variable {P : ℤ[X]} {z w : ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {K : Type} [Field K] [CharZero K] {x : K} {b : Basis Unit K Ω[K⁄ℚ]}
variable {φ : K →+* U u} {Q : ℕ → ℕ}

structure Good (P : ℤ[X]) (q : ℕ) : Prop where
  pos : 0< q
  val : value P q≠0
  wt : weight P q≠0

structure Sample (P : ℤ[X]) (φ : K →+* U u) (x : K) (Q : ℕ → ℕ) : Prop where
  ex : φ x=N u Q
  good : ∀ i, Good P (Q i)

variable (h : Sample P φ x Q)
include h

omit [CharZero K] in
lemma Sample.nx : x≠0 := by
  apply (map_ne_zero φ).mp
  rw [h.ex]
  exact N_ne _ (fun i => (h.good i).pos)

lemma Sample.nr : red P x ≠ 0 := by
  apply (map_ne_zero φ).mp
  rw [real_red h.ex]
  exact mk_ne_zero.mpr (.of_forall fun i => by exact_mod_cast (h.good i).val)

lemma Sample.nb : blue P x ≠ 0 := by
  apply (map_ne_zero φ).mp
  rw [real_blue h.ex]
  exact mk_ne_zero.mpr (.of_forall fun i => by exact_mod_cast (h.good i).wt)

lemma Sample.entry (j : Bool) (e : Unit) :
    φ (row x (red P x) j e)=
      liftQ u (fun i => row (Q i:ℚ) (value P (Q i):ℚ) j e) := by
  cases j
  · exact h.ex
  · exact real_red h.ex _

lemma Sample.rat (j : Bool) :
    φ (ratio (red P x) (blue P x) j)=
      liftQ u (fun i => ratio (value P (Q i):ℚ) (weight P (Q i):ℚ) j) := by
  cases j
  · exact (map_one φ).trans (map_one (liftQ u)).symm
  · change φ (blue P x / red P x)=liftQ u (fun i =>
      (weight P (Q i):ℚ)/(value P (Q i):ℚ))
    rw [map_div₀,div_eq_iff ((map_ne_zero φ).mpr h.nr),real_red h.ex,
      real_blue h.ex,←map_mul]
    apply congrArg (liftQ u)
    funext i
    exact (div_mul_cancel₀ _ (by exact_mod_cast (h.good i).val :
      (value P (Q i):ℚ) ≠ 0)).symm

#print axioms Sample.nx
#print axioms Sample.nr
#print axioms Sample.nb
#print axioms Sample.entry
#print axioms Sample.rat
end
end SigmaEider

/- Comparison of the radical saving and the relative Jacobian bound. -/

namespace SigmaEider
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Polynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {q c m p : ℕ}
variable {P : ℤ[X]} {z w : ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {K : Type} [Field K] [CharZero K] {x : K} {b : Basis Unit K Ω[K⁄ℚ]}
variable {φ : K →+* U u} {Q : ℕ → ℕ}

theorem compare [Algebra.EssFiniteType ℚ K] (h : Sample P φ x Q)
    (M : Model H φ) (hb : b ()=dlog ℚ x)
    (hc : 0< c) (hu : ∀ i, Pays (value P (Q i)) (weight P (Q i)) c)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in u, gain (Q i) c (value P (Q i)) ≤ charge ℚ ℚ + ε*H i := by
  have ht := fun z => mem_bddHeight.mp (M.ht z)
  have hd : ∃ l : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ l := ⟨_,fun _ => le_rfl⟩
  have hj (j) : ratio (red P x) (blue P x) j ≠ 0 := by
    cases j
    · exact one_ne_zero
    · exact div_ne_zero h.nb h.nr
  have bound := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd M.lim (cheap_Q M.lim) ht b (row x (red P x)) (row_ne h.nx h.nr)
    (ratio (red P x) (blue P x)) (jacobian h.nx hb (P.map ι)) hj he
  have hv : ∀ᶠ i in u, ∀ j, ratio (value P (Q i):ℚ) (weight P (Q i):ℚ) j=
      (φ (ratio (red P x) (blue P x) j)).rep i :=
    eventually_all.mpr fun j => mk_eq_iff.mp (h.rat j).symm
  have hf : ∀ᶠ i in u, ∀ j k, row (Q i:ℚ) (value P (Q i):ℚ) j k=
      (φ (row x (red P x) j k)).rep i :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => mk_eq_iff.mp (h.entry j k).symm
  filter_upwards [hv,hf,bound] with i aj ax w
  apply lower (hu i) hc (h.good i).val (h.good i).wt (h.good i).pos
  intro sel
  simpa only [← aj,← ax] using w sel

#print axioms compare
end
end SigmaEider

/- Uniform comparison at all sufficiently large positive arguments. -/

namespace SigmaEider
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Polynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {q c m p : ℕ}
variable {P : ℤ[X]} {z w : ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {K : Type} [Field K] [CharZero K] {x : K} {b : Basis Unit K Ω[K⁄ℚ]}
variable {φ : K →+* U u} {Q : ℕ → ℕ}

set_option maxHeartbeats 240000 in
theorem at_samples (g : ∀ i, Good P (Q i)) (l : Tendsto Q u atTop)
    (hc : 0< c) (hp : ∀ i, Pays (value P (Q i)) (weight P (Q i)) c)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in u, gain (Q i) c (value P (Q i)) ≤ charge ℚ ℚ+ε*log (Q i:ℝ) := by
  let H := fun i => log (Q i:ℝ)
  have hl : Tendsto H u atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp l)
  obtain ⟨K,k,cz,f,φ,x,y,ex,_,M,G⟩ :=
    makeModel hl (N u Q) (fun _ : Empty => N u Q)
      (bounded_input hl (fun i => (g i).pos) (fun _ => le_rfl))
      (fun i => i.elim)
  have ht : Set.range y=∅ := Set.eq_empty_of_forall_notMem (fun _ ⟨i,_⟩ => i.elim)
  have hg : insert x (Set.range y)={x} := by ext t; simp [ht]
  rw [hg] at G
  have hs : Sample P φ x Q := ⟨ex,g⟩
  have ha : Transcendental ℚ x := transcend (φ:=φ) (Q:=Q) ex l
  obtain ⟨b,hb⟩ := frame (x:=x) G ha
  exact compare hs M hb hc hp he

theorem uniform (P : ℤ[X]) (hc : 0< c) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ q : ℕ in atTop, Good P q → Pays (value P q) (weight P q) c →
      gain q c (value P q) ≤ charge ℚ ℚ+ε*log (q:ℝ) := by
  rw [eventually_atTop]
  by_contra! h
  choose Q hQ hg hp hn using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have hl : Tendsto Q u atTop := tendsto_atTop_mono hQ tl
  obtain ⟨i,hi⟩ := (at_samples hg hl hc hp he).exists
  exact (hn i).not_ge hi

#print axioms at_samples
#print axioms uniform
end
end SigmaEider

/- A uniform Bezout witness for an irreducible logarithmic derivative. -/

namespace SigmaEider
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Polynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {q c m p : ℕ}
variable {P : ℤ[X]} {z w : ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {K : Type} [Field K] [CharZero K] {x : K} {b : Basis Unit K Ω[K⁄ℚ]}
variable {φ : K →+* U u} {Q : ℕ → ℕ}

lemma separate (hi : Irreducible (P.map ι)) (hd : 2≤ P.natDegree) :
    IsCoprime (P.map ι) ((X*derivative P).map ι) := by
  have hp : 2≤(P.map ι).natDegree := by
    rw [natDegree_map_eq_of_injective SigmaSora.injected]; exact hd
  have hn : (P.map ι).natDegree≠0 := by omega
  rw [Polynomial.map_mul,Polynomial.map_X,←derivative_map]
  apply IsCoprime.mul_right
  · apply (hi.isCoprime_or_dvd X).resolve_right
    intro hw
    have ht := natDegree_le_of_dvd hw X_ne_zero
    rw [natDegree_X] at ht
    omega
  · apply (hi.isCoprime_or_dvd _).resolve_right
    intro hw
    exact (natDegree_derivative_lt hn).not_ge
      (natDegree_le_of_dvd hw (derivative_ne_zero.mpr hn))

lemma pay (hi : Irreducible (P.map ι)) (hd : 2≤ P.natDegree) (m : ℕ) :
    ∃ c : ℕ, m≤ c ∧ ∀ q : ℕ, Pays (value P q) (weight P q) c := by
  obtain ⟨d,U,V,hp,he⟩ := SigmaSora.bezout (separate hi hd)
  refine ⟨m*d,Nat.le_mul_of_pos_right _ hp,?_⟩
  intro q
  have ht := congrArg (eval (q:ℤ)) he
  rw [eval_add,eval_mul,eval_mul,eval_C] at ht
  refine ⟨m*U.eval (q:ℤ),m*V.eval (q:ℤ),?_⟩
  unfold value weight
  rw [Nat.cast_mul]
  linear_combination (m:ℤ)*ht

#print axioms separate
#print axioms pay
end
end SigmaEider

/- An elementary archimedean estimate for a polynomial of degree at least two. -/

namespace SigmaEider
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Polynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {q c m p : ℕ}
variable {P : ℤ[X]} {z w : ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {K : Type} [Field K] [CharZero K] {x : K} {b : Basis Unit K Ω[K⁄ℚ]}
variable {φ : K →+* U u} {Q : ℕ → ℕ}

lemma eventually_ne (hp : P≠0) : ∀ᶠ q : ℕ in atTop, value P q≠0 := by
  have hm : P.map ι≠0 := (Polynomial.map_eq_zero_iff SigmaSora.injected).not.mpr hp
  have ht := Polynomial.eventually_atTop_not_isRoot _ hm
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht] with q hq
  intro he
  apply hq
  rw [IsRoot.def]
  unfold value at he
  simpa using congrArg ι he

lemma prepared (hd : 2≤ P.natDegree) : ∀ᶠ q : ℕ in atTop, Good P q := by
  have hn : P.natDegree≠0 := by omega
  have hp := ne_zero_of_natDegree_gt (show 0< P.natDegree by omega)
  have hw := mul_ne_zero (X_ne_zero (R:=ℤ)) (derivative_ne_zero.mpr hn)
  filter_upwards [eventually_gt_atTop 0,eventually_ne hp,eventually_ne hw] with q hq hi hj
  exact ⟨hq,hi,hj⟩

lemma growth (hd : 2≤ P.natDegree) :
    ∃ d : ℕ, 0< d ∧ ∀ᶠ q : ℕ in atTop, (q:ℝ)^2 ≤ (d:ℝ) * |(value P q:ℝ)| := by
  let R := P.map (Int.castRingHom ℝ)
  have hr : R.natDegree=P.natDegree :=
    natDegree_map_eq_of_injective (f:=Int.castRingHom ℝ) Int.cast_injective _
  have hx : (X^2:ℝ[X]).degree≤ R.degree := by
    have hn : R≠0 := ne_zero_of_natDegree_gt (show 1< R.natDegree by omega)
    rw [degree_eq_natDegree hn,degree_X_pow,hr]
    exact WithBot.coe_le_coe.mpr hd
  have ht : ∃ v : ℝ, Tendsto (fun t : ℝ => (X^2:ℝ[X]).eval t / R.eval t)
      atTop (nhds v) := by
    rcases hx.eq_or_lt with he|hl
    · exact ⟨_,div_tendsto_atTop_leadingCoeff_div_of_degree_eq _ _ he⟩
    · exact ⟨_,div_tendsto_atTop_zero_of_degree_lt _ _ hl⟩
  obtain ⟨v,hv⟩ := ht
  obtain ⟨d,hg⟩ := exists_nat_gt |v|
  have hn : 0< d := by exact_mod_cast (abs_nonneg v).trans_lt hg
  refine ⟨d,hn,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hv.abs.eventually_lt_const hg),
    prepared hd] with q he hq
  have hm : R.eval (q:ℝ)=(value P q:ℝ) := by simp [R,value]
  change |(X^2:ℝ[X]).eval (q:ℝ)/R.eval (q:ℝ)| < (d:ℝ) at he
  rw [hm,eval_pow,eval_X,abs_div,abs_of_nonneg (sq_nonneg _)] at he
  exact ((div_lt_iff₀ (abs_pos.mpr (by exact_mod_cast hq.val))).mp he).le

#print axioms eventually_ne
#print axioms prepared
#print axioms growth
end
end SigmaEider

/- Quantitative support and the one-variable obstruction used by SigmaSora. -/

namespace SigmaEider
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Polynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {q c m p : ℕ}
variable {P : ℤ[X]} {z w : ℤ}
local notation "ι" => Int.castRingHom ℚ
variable {K : Type} [Field K] [CharZero K] {x : K} {b : Basis Unit K Ω[K⁄ℚ]}
variable {φ : K →+* U u} {Q : ℕ → ℕ}

theorem support_size (hi : Irreducible (P.map ι)) (hd : 2≤ P.natDegree)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, 0< m →
      (∀ p : ℕ, p.Prime → (p:ℤ) ∣ value P q → p ∣ m) →
      (1-ε)*log (q:ℝ)< log (m:ℝ) := by
  obtain ⟨d,hd',hh⟩ := growth hd
  obtain ⟨c,hc,hp⟩ := pay hi hd d
  have h0 := hd'.trans_le hc
  have ht : Tendsto (fun q : ℕ => log (q:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hv := ht.eventually (eventually_gt_atTop
    ((charge ℚ ℚ+2*log (c:ℝ))/(ε/2)))
  filter_upwards [hh,hv,uniform P h0 (half_pos he),prepared hd] with q hx hy hu hq
  intro m hm hs
  have hn : (q:ℝ)^2 ≤ (c:ℝ) * |(value P q:ℝ)| :=
    hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (abs_nonneg _))
  have hl := saving hq.pos h0 hm hs hn
  have hr := (div_lt_iff₀ (half_pos he)).mp hy
  linarith [hu hq (hp q)]

theorem escape : SigmaSora.Escape := by
  intro R hi hd m hm
  have ht : Tendsto (fun q : ℕ => log (q:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh := support_size hi hd (by norm_num : (0:ℝ)<1/2)
  apply eventually_atTop.mp
  filter_upwards [ht.eventually (eventually_ge_atTop (2*log (m:ℝ))),hh] with q hq hs
  intro _ h
  linarith [hs m hm h]

theorem separation (A B : ℚ[X]) (ha : A≠0) :
    ∃ ε : ℚ, 0<ε ∧ ∀ᶠ q : ℕ in atTop, ∀ r : ℕ, SigmaSora.Pair q r →
      ε ≤ |B.eval (q:ℚ)/A.eval (q:ℚ)-r| :=
  SigmaSora.separated escape A B ha

#print axioms support_size
#print axioms escape
#print axioms separation
end
end SigmaEider

/- Uniform rational-function separation once the sum of the bases is large. -/

namespace SigmaEider
noncomputable section
open Filter Finset Polynomial
open ArithmeticFunction SigmaExtension
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body)
variable {q r : ℕ}

lemma gap_eq (q r : ℕ) : SigmaSora.gap q r=SigmaSpoke.delta q r := by
  apply Nat.add_right_cancel (m:=q^2*r^2)
  rw [SigmaSpoke.tri_eval]
  unfold SigmaSora.gap SigmaSpoke.tri
  ring

lemma as_fit (h : SigmaSora.Pair q r) : SigmaAxle.Fit q r := by
  have he : q≠r := by
    intro e
    have ht := h.rel.gcd_eq_one
    rw [e,Nat.gcd_self] at ht
    exact h.last.ne ht.symm
  exact ⟨h.first,h.last,he,fun p hp hd => h.ok _ hp (by rwa [gap_eq])⟩

lemma large_first (N : ℕ) :
    ∃ B : ℕ, ∀ q r : ℕ, SigmaSora.Pair q r → B≤ q+r → N≤ q := by
  choose f hf using SigmaAxle.fixed
  let S := (Finset.range N).image f
  refine ⟨N+S.sup id,?_⟩
  intro q r hp hb
  by_contra! he
  have hv : f q≤ S.sup id :=
    Finset.le_sup (f:=id) (Finset.mem_image_of_mem f (Finset.mem_range.mpr he))
  have := hf q r (as_fit hp)
  omega

theorem both (A B : ℚ[X]) (ha : A≠0) :
    ∃ ε : ℚ, 0<ε ∧ ∃ N : ℕ, ∀ q r : ℕ, SigmaSora.Pair q r → N≤ q+r →
      ε ≤ |B.eval (q:ℚ)/A.eval (q:ℚ)-r| := by
  obtain ⟨e,he,ht⟩ := separation A B ha
  obtain ⟨n,hn⟩ := eventually_atTop.mp ht
  obtain ⟨d,hd⟩ := large_first n
  exact ⟨e,he,d,fun q r hp hb => hn _ (hd q r hp hb) r hp⟩

#print axioms gap_eq
#print axioms as_fit
#print axioms large_first
#print axioms both
end
end SigmaEider

/- Application to arbitrary starts of the divisor-sum iteration. -/

namespace SigmaEider
noncomputable section
open Filter Finset Polynomial
open ArithmeticFunction SigmaExtension
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body)
variable {q r : ℕ}

theorem direct (A B : ℚ[X]) (ha : A≠0) :
    ∃ ε : ℚ, 0<ε ∧ ∃ N : ℕ,
    ∀ n : ℕ, 1< n → (∀ i a b : ℕ, (fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
    let X := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i, Squarefree (X i)) ∨
    ∀ i l q r : ℕ, q.Prime → r.Prime → q≠r → N≤ q+r →
      (∀ j< l, body (X (i+j))=q^2*r^2) → 2*(σ 1 (q^2*r^2)-q^2*r^2) ≤ l →
      ε ≤ |B.eval (q:ℚ)/A.eval (q:ℚ)-r| := by
  obtain ⟨ε,he,N,hN⟩ := both A B ha
  refine ⟨ε,he,N,?_⟩
  intro n hn ok X
  by_cases done : ∃ i, Squarefree (X i)
  · exact Or.inl done
  have step (i : ℕ) : X (i+1)=σ 1 (X i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < X i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit X := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  right
  intro i l q r a b c d v w
  rw [SigmaSpoke.sigma_eval a b c] at w
  have h := SigmaSpoke.regular_of_run o v a b c w
  apply hN q r _ d
  exact ⟨a.one_lt,b.one_lt,(Nat.coprime_primes a b).mpr c,fun p hp hv =>
    h p hp (by rwa [←gap_eq])⟩

#print axioms direct
end
end SigmaEider
