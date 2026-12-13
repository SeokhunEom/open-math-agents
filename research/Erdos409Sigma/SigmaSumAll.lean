import SigmaUltralogAffineAll

/-! The finite part of the logarithmic height on rational numbers. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
def localDen (q : ℚ) : Place ℚ → ℝ
  | .inf _ => 0
  | .fin v => max 0 (log (v.abv q))

def den (q : ℚ) := mean (localDen q)

lemma ld_nn (q : ℚ) (v : Place ℚ) : 0≤ localDen q v := by
  cases v with
  | inf => exact le_rfl
  | fin => exact le_max_left ..

lemma den_mean (q : ℚ) : HasMean (localDen q) (den q) := by
  refine ⟨?_,rfl⟩
  apply (Place.hasFiniteSupport_log q).subset
  intro v
  simp only [Function.mem_support]
  cases v with
  | inf => simp [localDen]
  | fin v =>
    contrapose!
    intro h
    rw [Place.abv_fin] at h
    simp [localDen,h]

lemma den_le (q : ℚ) : den q≤2*height q := by
  apply (den_mean q).le (log_mean q)
  intro v
  cases v with
  | inf => exact abs_nonneg _
  | fin => exact max_le (abs_nonneg _) (le_abs_self _)

lemma den_nat (n : ℕ) : den n≤0 := by
  apply (den_mean n).le hasMean_zero
  intro v
  cases v with
  | inf => exact le_rfl
  | fin v =>
    have h := ord.unit_bound v n
    rw [Int.cast_natCast] at h
    exact max_le le_rfl (Real.log_nonpos (v.abv.nonneg _) h)

lemma den_neg (q : ℚ) : den (-q)≤ den q := by
  apply (den_mean _).le (den_mean _)
  intro v
  cases v <;> simp [localDen]

lemma den_mul (x y : ℚ) : den (x*y)≤ den x+den y := by
  apply (den_mean _).le ((den_mean _).add (den_mean _))
  intro v
  refine le_trans ?_ (le_refl (localDen x v+localDen y v))
  have hn := add_nonneg (ld_nn x v) (ld_nn y v)
  cases v with
  | inf => exact hn
  | fin v =>
    apply max_le hn
    by_cases h : x*y=0
    · rw [h,map_zero,Real.log_zero]; exact hn
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
    rw [map_mul,Real.log_mul (v.abv.pos a).ne' (v.abv.pos b).ne']
    exact add_le_add (le_max_right ..) (le_max_right ..)

lemma den_add (x y : ℚ) : den (x+y)≤ den x+den y := by
  apply (den_mean _).le ((den_mean _).add (den_mean _))
  intro v
  have hx := ld_nn x v
  have hy := ld_nn y v
  have hn := add_nonneg hx hy
  cases v with
  | inf => exact hn
  | fin v =>
    apply max_le hn
    by_cases h : x+y=0
    · rw [h,map_zero,Real.log_zero]; exact hn
    rcases le_max_iff.mp (v.isNonarchimedean x y) with l|l
    · exact (Real.log_le_log (v.abv.pos h) l).trans
        ((le_max_right _ _).trans (le_add_of_nonneg_right hy))
    · exact (Real.log_le_log (v.abv.pos h) l).trans
        ((le_max_right _ _).trans (le_add_of_nonneg_left hx))

#print axioms ld_nn
#print axioms den_mean
#print axioms den_le
#print axioms den_nat
#print axioms den_neg
#print axioms den_mul
#print axioms den_add
end
end SigmaSum

/-! Rationals with negligible denominator in the ultraproduct. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
lemma den_ratio {D A : ℕ} (dp : 0< D) (ap : 0< A) (cop : D.Coprime A) :
    log (D:ℝ) ≤ den ((A:ℚ)/D) := by
  have hm := (hasMean_arch (P:=Place ℚ) (log (D:ℝ))).sub (hasMean_log (D:ℚ))
  rw [sub_zero] at hm
  apply hm.le (den_mean _)
  intro v
  change arch v (log (D:ℝ))-log (v.abv (D:ℚ))≤localDen ((A:ℚ)/D) v
  cases v with
  | inf v =>
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),
      ← Int.cast_natCast (R:=ℚ) D,inf_log,Int.cast_natCast,sub_self]
    exact le_rfl
  | fin v =>
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h)),
      zero_sub,←Int.cast_natCast (R:=ℚ) D,Place.abv_fin]
    change ord v D≤ max 0 (log (v.abv ((A:ℚ)/((D:ℤ):ℚ))))
    rw [Int.cast_natCast]
    rcases le_or_gt (ord v D) 0 with h|h
    · exact le_max_of_le_left h
    exact le_max_of_le_right (mark_order v cop (dvd_refl _) dp ap h)

def Whole (u : Ultrafilter ℕ) (H : ℕ → ℝ) (z : U u) :=
  Tiny u H (fun i => den (z.rep i))

lemma whole_mk {a : ℕ → ℚ} :
    Whole u H (liftQ u a) ↔ Tiny u H (fun i => den (a i)) := by
  unfold Whole Tiny
  exact forall_congr' fun _ => forall_congr' fun _ =>
    eventually_congr ((eventually_rep_mk u a).mono fun _ h => by simp only [liftQ,h])

lemma whole_little (hh : Tendsto H u atTop) {z : U u} (h : z∈little hh) :
    Whole u H z :=
  ((mem_little.mp h).mul hh (by norm_num : (0:ℝ)≤2)).mono (.of_forall fun _ => den_le _)

lemma whole_nat (hh : Tendsto H u atTop) (a : ℕ → ℕ) : Whole u H (N u a) :=
  whole_mk.mpr ((Tiny.const hh 0).mono (.of_forall fun i => den_nat (a i)))

variable {p q : U u}

lemma Whole.neg (a : Whole u H p) : Whole u H (-p) := by
  rw [←mk_rep p,←map_neg]
  exact whole_mk.mpr (Tiny.mono a (.of_forall fun _ => den_neg _))

lemma Whole.add (a : Whole u H p) (b : Whole u H q) : Whole u H (p+q) := by
  rw [←mk_rep p,←mk_rep q,←map_add]
  exact whole_mk.mpr ((Tiny.add a b).mono (.of_forall fun _ => den_add ..))

lemma Whole.mul (a : Whole u H p) (b : Whole u H q) : Whole u H (p*q) := by
  rw [←mk_rep p,←mk_rep q,←map_mul]
  exact whole_mk.mpr ((Tiny.add a b).mono (.of_forall fun _ => den_mul ..))

lemma Whole.sub (a : Whole u H p) (b : Whole u H q) : Whole u H (p-q) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

#print axioms den_ratio
#print axioms whole_mk
#print axioms whole_little
#print axioms whole_nat
#print axioms Whole.neg
#print axioms Whole.add
#print axioms Whole.mul
#print axioms Whole.sub
end
end SigmaSum

/-! Where an ordinary derivative has a large pole, use its logarithmic differential. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
def delta (q r : ℚ) (v : Place ℚ) :=
  localDen (q*r) v - 2*localDen q v

lemma local_gain {q r : ℚ} (v : Place ℚ) (hq : q≠0) (hr : r≠0)
    (h : 0< delta q r v) :
    delta q r v ≤ log (v.abv r)-fee q v := by
  have l : fee q v ≤ |log (v.abv q)| := by
    by_cases z : v.abv q=1
    · rw [fee_zero z]; exact abs_nonneg _
    exact (penalty_le ..).trans ((Transfer.step_ticks v q).le_abs_log (v.abv.pos hq) z)
  cases v with
  | inf => simp [delta,localDen] at h
  | fin v =>
    simp only [delta,localDen,Place.abv_fin,map_mul,Real.log_mul (v.abv.pos hq).ne'
      (v.abv.pos hr).ne'] at h l ⊢
    rcases le_total (log (v.abv q)) 0 with c|c
    · rw [abs_of_nonpos c] at l
      rw [max_eq_left c] at h ⊢
      rcases le_total (log (v.abv q)+log (v.abv r)) 0 with w|w
      · rw [max_eq_left w] at h; linarith
      rw [max_eq_right w]; linarith
    rw [abs_of_nonneg c] at l
    rw [max_eq_right c] at h ⊢
    rcases le_total (log (v.abv q)+log (v.abv r)) 0 with w|w
    · rw [max_eq_left w] at h; linarith
    rw [max_eq_right w]; linarith

lemma pick [Fintype I] [DecidableEq I] {q r : ℚ} (hq : q≠0) (hr : r≠0)
    (a : I → ℚ) (j : I) (F : Option Unit → I → ℚ) (J : Option Unit → ℚ)
    (hf : ∀ k i,F k i=points q a (fun _ : Unit => j) k i)
    (hj : ∀ k,J k=dets (fun _ : Unit => r) k) (v : Place ℚ) :
    ∃ k, delta q r v - ∑ i, fee (a i) v ≤ log (v.abv (J k))-penalty v (F k) := by
  rcases le_or_gt (delta q r v) 0 with h|h
  · refine ⟨none,?_⟩
    have f : F none=a := funext fun i => hf none i
    have w := fee_le_sum 1 a a (fun _ => Or.inr rfl) v
    rw [fee_zero (by rw [map_one]),zero_add] at w
    rw [f,hj,show dets (fun _ : Unit => r) none = 1 from rfl,map_one,Real.log_one]
    exact sub_le_sub h w
  refine ⟨some (),?_⟩
  have w := fee_le_sum q a (F (some ())) (fun i => by rw [hf]; exact point_mem ..) v
  rw [hj,show dets (fun _ : Unit => r) (some ())=r from rfl]
  linarith only [local_gain v hq hr h,w]

#print axioms local_gain
#print axioms pick
end
end SigmaSum

/-! The excess finite denominator is bounded by the cost of the basis. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
lemma finite_bound [Fintype I] [DecidableEq I] {q r : ℚ} (hq : q≠0) (hr : r≠0)
    (a : I → ℚ) (ha : ∀ i,a i≠0) (j : I) (F : Option Unit → I → ℚ) (J : Option Unit → ℚ)
    (hf : ∀ k i,F k i=points q a (fun _ : Unit => j) k i)
    (hj : ∀ k,J k=dets (fun _ : Unit => r) k)
    {L : ℝ} (h : ∀ sel : Place ℚ → Option Unit, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (J (sel v))) - penalty v (F (sel v))) ≤ L) :
    den (q*r)-2*den q ≤ L + ∑ i, cost (a i) := by
  choose sel hs using pick hq hr a j F J hf hj
  have hn (k i) : F k i ≠ 0 := by
    rw [hf]
    rcases point_mem q a (fun _ : Unit => j) k i with e|e
    · exact e.symm ▸ hq
    exact e.symm ▸ ha i
  have hm : HasMean (fun v : Place ℚ => log (v.abv (J (sel v))) - penalty v (F (sel v)))
      (∑ᶠ v : Place ℚ, v.weight * (log (v.abv (J (sel v))) - penalty v (F (sel v)))) :=
    ⟨(finiteSupport_log J sel).sub (finiteSupport_penalty hn sel),rfl⟩
  have s := hasMean_sum (s:=Finset.univ) (f:=fun i => fee (a i))
    (m:=fun i => cost (a i)) (fun i _ => fee_mean (ha i))
  have w : HasMean (delta q r) (den (q*r)-2*den q) :=
    (den_mean _).sub ((den_mean _).const_mul _)
  exact sub_le_iff_le_add.mp (((w.sub s).le hm hs).trans (h sel))

#print axioms finite_bound
end
end SigmaSum

/-! In a basis of sparse logarithmic differentials, ordinary differentiation preserves negligible denominators. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
variable [Algebra.EssFiniteType ℚ K] [Fintype I] [DecidableEq I]
variable (M : Model H φ) (B : LogBasis H φ b)

include M B in
theorem preserve {x r : K} (hx : x≠0) (i : I) (hr : r=b.repr (dlog ℚ x) i)
    (nz : r≠0) (w : Whole u H (φ x)) : Whole u H (φ (x*r)) := by
  obtain ⟨a,ha,sa,hb⟩ := B.data
  let j := fun _ : Unit => i
  let R := fun _ : Unit => r
  let f := points x a j
  have hf (k l) : f k l≠0 := by
    unfold f
    rcases point_mem x a j k l with h|h
    · exact h.symm ▸ hx
    exact h.symm ▸ ha l
  have hn : ∀ k, dets R k≠0 := by
    rintro (_|k)
    · exact one_ne_zero
    exact nz
  have ht := fun z => mem_bddHeight.mp (M.ht z)
  have hd : ∃ l : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ l := ⟨_,fun _ => le_rfl⟩
  have pos (y : K) (h : y≠0) : ∀ᶠ n in u, (φ y).rep n≠0 :=
    mk_ne_zero.mp (by rw [mk_rep]; exact (map_ne_zero φ).mpr h)
  have an : ∀ᶠ n in u, ∀ l, (φ (a l)).rep n≠0 :=
    eventually_all.mpr fun l => pos _ (ha l)
  have ts := Tiny.sum M.lim Finset.univ (fun l n => cost ((φ (a l)).rep n)) (fun l _ => sa l)
  have cnt := ((Tiny.const M.lim (charge ℚ ℚ)).add ts).add
    (Tiny.mul M.lim w (by norm_num : (0:ℝ)≤2))
  intro ε he
  have he' : 0<ε/2 := by positivity
  have bound := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd M.lim (cheap_Q M.lim) ht b f hf (dets R)
    (jac_points x a j b hb R (fun _ => hr)) hn he'
  filter_upwards [an,pos x hx,pos r nz,(eval_quot φ).one,(eval_quot φ).mul x r,bound,cnt _ he']
    with n nc nx nr no ne nb nt
  have eF (k l) : (φ (f k l)).rep n =
      points ((φ x).rep n) (fun t => (φ (a t)).rep n) j k l := by
    cases k with
    | none => rfl
    | some k => by_cases h : l=j k <;> simp [f,points,h]
  have eJ (k) : (φ (dets R k)).rep n=dets (fun _ : Unit => (φ r).rep n) k := by
    cases k with
    | none => exact no
    | some => rfl
  have z := finite_bound nx nr _ nc i _ _ eF eJ nb
  rw [ne]
  linarith only [z,nt]

#print axioms preserve
end
end SigmaSum

/-! Subtracting a negligible scalar multiple of the input preserves the same condition. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
variable [Algebra.EssFiniteType ℚ K] [Fintype I] [DecidableEq I]
variable (M : Model H φ) (B : LogBasis H φ b)

include M B in
lemma coord (i : I) (h : Whole u H (φ x)) : Whole u H (φ (b.coord i (D ℚ K x))) := by
  by_cases hx : x=0
  · rw [hx,map_zero,map_zero,map_zero]
    exact whole_little M.lim (zero_mem _)
  have e : b.coord i (D ℚ K x) = x*b.repr (dlog ℚ x) i := by
    rw [dlog,map_smul,Finsupp.smul_apply,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ hx,one_mul]
    rfl
  rw [e]
  by_cases hz : b.repr (dlog ℚ x) i=0
  · rw [hz,mul_zero,map_zero];exact whole_little M.lim (zero_mem _)
  exact preserve M B hx i rfl hz h

include B in
lemma operate (i : I) (t : K) (ht : t∈M.L) (h : Whole u H (φ x)) :
    Whole u H (φ (b.coord i (D ℚ K x)-t*x)) := by
  rw [map_sub,map_mul]
  exact (coord M B i h).sub ((whole_little M.lim (M.mem_L.mp ht)).mul h)

#print axioms coord
#print axioms operate
end
end SigmaSum

/-! An isolated multiplicative class in a sparse sum must have negligible denominator. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
variable [Algebra.EssFiniteType ℚ K] [Fintype I] [DecidableEq I]
variable (M : Model H φ) (B : LogBasis H φ b)

variable {W : A → K}

include B in
theorem isolate (G : Adapted M.L b)
    (nz : ∀ j, W j≠0) (sp : ∀ j, Sparse u H (φ (W j)))
    (j : A) (sep : ∀ k, k≠j → W j/W k∉M.L)
    (s : Finset A) (hj : j∈s) (c : A → K) (hc : ∀ i,c i∈M.L) (pos : c j≠0)
    (h : Whole u H (φ (∑ k∈s, c k*W k))) : Whole u H (φ (W j)) := by
  classical
  have ss := Finset.insert_erase hj
  rw [←ss] at h
  generalize e : s.erase j=t at h
  have no : j∉t := by rw [←e];simp
  clear e
  induction t using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.sum_insert no,Finset.sum_empty,add_zero,map_mul] at h
    have v := (whole_little M.lim (M.mem_L.mp (inv_mem (hc j)))).mul h
    rwa [map_inv₀,inv_mul_cancel_left₀ ((map_ne_zero φ).mpr pos)] at v
  | @insert a t ha ih =>
    have ja : j≠a := fun e => no (e.symm ▸ Finset.mem_insert_self a t)
    have jt : j∉t := fun hj => no (Finset.mem_insert_of_mem hj)
    obtain ⟨i,hi,ne⟩ := separated M G (nz j) (nz a) (sep a ja.symm)
    let w := fun k => b.repr (dlog ℚ (W k)) i
    have hw (k) : w k∈M.L := M.mem_L.mpr (B.coeff M (nz k) (sp k) i)
    let d := fun k => (w k-w a)*c k
    have hd (k) : d k∈M.L := mul_mem (sub_mem (hw k) (hw a)) (hc k)
    refine ih d hd (mul_ne_zero (sub_ne_zero.mpr ne) pos) ?_ jt
    have v := operate M B i (w a) (hw a) h
    have eq (S : Finset A) :
        b.coord i (D ℚ K (∑ k∈S,c k*W k))-w a*(∑ k∈S,c k*W k)=∑ k∈S,d k*W k := by
      rw [map_sum,map_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [eigen i hi (hc k) (nz k)]
      unfold d w
      ring
    rw [eq,Finset.insert_comm,Finset.sum_insert (by simp [ja.symm,ha] : a∉insert j t),
      show d a=0 by simp [d],zero_mul,zero_add] at v
    exact v

#print axioms isolate
end
end SigmaSum

/-! A finite sum cannot hide a single term with large denominator and distinct height class. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
theorem projection [Finite A] (hh : Tendsto H u atTop) (W : A → U u)
    (nz : ∀ j,W j≠0) (bd : ∀ j,W j∈small hh) (sp : ∀ j,Sparse u H (W j))
    (j : A) (sep : ∀ k,k≠j → W j/W k∉little hh)
    (s : Finset A) (hj : j∈s) (h : Whole u H (∑ k∈s,W k)) : Whole u H (W j) := by
  obtain ⟨K,_,_,_,φ,z,w,hz,hw,M,gen⟩ := makeModel hh 1 W (one_mem _) bd
  have hn (a) : w a≠0 := (map_ne_zero φ).mp (by rw [hw]; exact nz a)
  have sw (a) : Sparse u H (φ (w a)) := by rw [hw];exact sp a
  have zh : z=1 := φ.injective (hz.trans (map_one φ).symm)
  have full : dSpan ℚ ((M.L : Set K) ∪ Set.range w)=⊤ := by
    rw [dSpan_eq_top]
    have le : IntermediateField.adjoin ℚ (insert z (Set.range w)) ≤
        IntermediateField.adjoin ℚ ((M.L : Set K) ∪ Set.range w) := by
      apply IntermediateField.adjoin.mono
      exact Set.insert_subset (Or.inl (zh.symm ▸ (one_mem M.L))) Set.subset_union_right
    exact top_unique (gen.ge.trans (le.trans (IntermediateField.le_acl _)))
  have cheap : ∀ x∈Set.range w,x≠0 → Sparse u H (φ x) := by
    rintro _ ⟨k,rfl⟩ _
    exact sw k
  obtain ⟨I,_,b,B,G⟩ := adapted M (Set.range w) cheap full
  rw [←hw j]
  apply isolate M B G hn sw j _ s hj (fun _ => 1) (fun _ => one_mem _) one_ne_zero
  · simpa only [one_mul,map_sum,hw] using h
  intro k ne
  rw [M.mem_L,map_div₀,hw,hw]
  exact sep k ne

#print axioms projection
end
end SigmaSum

/-! The real size and the finite denominator together bound the denominator of the inverse. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
def size (q : ℚ) := max 0 (log (q:ℝ))

lemma real_log (v : NumberField.InfinitePlace ℚ) (q : ℚ) :
    log ((Place.inf v).abv q)=log (q:ℝ) := by
  by_cases hq : q=0
  · simp [hq]
  have a : q.num≠0 := Rat.num_ne_zero.mpr hq
  have d : (q.den:ℤ)≠0 := by exact_mod_cast q.den_nz
  have g : ∀ (x y : ℤ), x≠0 → y≠0 →
      log ((Place.inf v).abv ((x:ℚ)/y))=log (((x:ℚ)/y:ℚ):ℝ) := by
    intro x y x0 y0
    rw [map_div₀,Real.log_div ((Place.inf v).abv.pos (by exact_mod_cast x0)).ne'
      ((Place.inf v).abv.pos (by exact_mod_cast y0)).ne',inf_log,inf_log,
      Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,
      Real.log_div (by exact_mod_cast x0) (by exact_mod_cast y0)]
  simpa only [Int.cast_natCast,Rat.num_div_den] using g _ _ a d

lemma size_nn (q : ℚ) : 0≤ size q := le_max_left ..

lemma size_le (q : ℚ) : size q≤2*height q := by
  apply (hasMean_arch (P:=Place ℚ) (size q)).le (log_mean q)
  intro v
  cases v with
  | inf v =>
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),real_log]
    exact max_le (abs_nonneg _) (le_abs_self _)
  | fin v =>
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h))]
    exact abs_nonneg _

lemma den_inv (q : ℚ) : den q⁻¹≤ size q+den q := by
  have hm := ((hasMean_arch (P:=Place ℚ) (size q)).add (den_mean q)).sub (hasMean_log q)
  rw [sub_zero] at hm
  apply (den_mean q⁻¹).le hm
  intro v
  change localDen q⁻¹ v ≤ arch v (size q)+localDen q v-log (v.abv q)
  cases v with
  | inf v =>
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),real_log,localDen,localDen,
      add_zero]
    exact sub_nonneg.mpr (le_max_right ..)
  | fin v =>
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h)),
      zero_add,localDen,localDen,Place.abv_fin,map_inv₀,Real.log_inv]
    exact max_le (sub_nonneg.mpr (le_max_right ..))
      (by linarith only [le_max_left 0 (log (v.abv q))])

lemma size_mul (x y : ℚ) : size (x*y)≤ size x+size y := by
  have n := add_nonneg (size_nn x) (size_nn y)
  apply max_le n
  by_cases z : x*y=0
  · rw [z,Rat.cast_zero,Real.log_zero]; exact n
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp z
  rw [Rat.cast_mul,Real.log_mul (by exact_mod_cast a) (by exact_mod_cast b)]
  exact add_le_add (le_max_right ..) (le_max_right ..)

lemma size_sub (x y : ℚ) : size (x-y)≤ log 2 + max (size x) (size y) := by
  have n := add_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    ((size_nn x).trans (le_max_left _ (size y)))
  apply max_le n
  by_cases z : x-y=0
  · rw [z,Rat.cast_zero,Real.log_zero]; exact n
  have p : 0 < |((x-y:ℚ):ℝ)| := abs_pos.mpr (by exact_mod_cast z)
  rw [←Real.log_abs]
  apply (Real.log_le_iff_le_exp p).mpr
  rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),Rat.cast_sub,two_mul]
  have h (a : ℚ) : |(a:ℝ)|≤ Real.exp (size a) := by
    by_cases g : a=0
    · rw [g,Rat.cast_zero,abs_zero]; exact (Real.exp_pos _).le
    rw [←Real.log_le_iff_le_exp (abs_pos.mpr (by exact_mod_cast g)),Real.log_abs]
    exact le_max_right ..
  exact (abs_sub _ _).trans (add_le_add ((h x).trans (Real.exp_le_exp.mpr (le_max_left ..)))
    ((h y).trans (Real.exp_le_exp.mpr (le_max_right ..))))

#print axioms real_log
#print axioms size_nn
#print axioms size_le
#print axioms den_inv
#print axioms size_mul
#print axioms size_sub
end
end SigmaSum

/-! A bound at the real place that does not charge the support of the new variable. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
lemma arch_pick [Fintype I] [DecidableEq I] {q r : ℚ}
    (a : I → ℚ) (j : I) (F : Option Unit → I → ℚ) (J : Option Unit → ℚ)
    (hf : ∀ k i,F k i=points q a (fun _ : Unit => j) k i)
    (hj : ∀ k,J k=dets (fun _ : Unit => r) k) (v : Place ℚ) :
    ∃ k, arch v (size r) - ∑ i, fee (a i) v ≤ log (v.abv (J k))-penalty v (F k) := by
  rcases le_or_gt (arch v (size r)) 0 with h|h
  · refine ⟨none,?_⟩
    have f : F none=a := funext fun i => hf none i
    have w := fee_le_sum 1 a a (fun _ => Or.inr rfl) v
    rw [fee_zero (by rw [map_one]),zero_add] at w
    rw [f,hj,show dets (fun _ : Unit => r) none = 1 from rfl,map_one,Real.log_one]
    exact sub_le_sub h w
  refine ⟨some (),?_⟩
  have p (v : NumberField.InfinitePlace ℚ) : penalty (.inf v) (F (some ()))=0 :=
    le_antisymm (penalty_le _ _) (penalty_nonneg _ _)
  have p0 := Finset.sum_nonneg (s:=Finset.univ) (fun k _ => fee_nn (a k) v)
  rw [hj,show dets (fun _ : Unit => r) (some ())=r from rfl]
  cases v with
  | fin v =>
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h))] at h
    exact (lt_irrefl _ h).elim
  | inf v =>
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl))] at h ⊢
    rw [p,sub_zero,real_log]
    exact (sub_le_self _ p0).trans (by unfold size at h ⊢;exact (max_eq_right
      (le_of_lt ((lt_max_iff.mp h).resolve_left (lt_irrefl _)))).le)

lemma arch_bound [Fintype I] [DecidableEq I] {q r : ℚ} (hq : q≠0)
    (a : I → ℚ) (ha : ∀ i,a i≠0) (j : I) (F : Option Unit → I → ℚ) (J : Option Unit → ℚ)
    (hf : ∀ k i,F k i=points q a (fun _ : Unit => j) k i)
    (hj : ∀ k,J k=dets (fun _ : Unit => r) k)
    {L : ℝ} (h : ∀ sel : Place ℚ → Option Unit, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (J (sel v))) - penalty v (F (sel v))) ≤ L) :
    size r ≤ L + ∑ i, cost (a i) := by
  choose sel hs using arch_pick (q:=q) (r:=r) a j F J hf hj
  have hn (k i) : F k i ≠ 0 := by
    rw [hf]
    rcases point_mem q a (fun _ : Unit => j) k i with e|e
    · exact e.symm ▸ hq
    exact e.symm ▸ ha i
  have hm : HasMean (fun v : Place ℚ => log (v.abv (J (sel v))) - penalty v (F (sel v)))
      (∑ᶠ v : Place ℚ, v.weight * (log (v.abv (J (sel v))) - penalty v (F (sel v)))) :=
    ⟨(finiteSupport_log J sel).sub (finiteSupport_penalty hn sel),rfl⟩
  have s := hasMean_sum (s:=Finset.univ) (f:=fun i => fee (a i))
    (m:=fun i => cost (a i)) (fun i _ => fee_mean (ha i))
  have w := hasMean_arch (P:=Place ℚ) (size r)
  exact sub_le_iff_le_add.mp (((w.sub s).le hm hs).trans (h sel))

#print axioms arch_pick
#print axioms arch_bound
end
end SigmaSum

/-! All logarithmic derivative coefficients have negligible real growth. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
variable [Algebra.EssFiniteType ℚ K] [Fintype I] [DecidableEq I]
variable (M : Model H φ) (B : LogBasis H φ b)

include M B in
theorem log_size {x r : K} (hx : x≠0) (i : I) (hr : r=b.repr (dlog ℚ x) i)
    (nz : r≠0) : Tiny u H (fun n => size ((φ r).rep n)) := by
  obtain ⟨a,ha,sa,hb⟩ := B.data
  let j := fun _ : Unit => i
  let R := fun _ : Unit => r
  let f := points x a j
  have hf (k l) : f k l≠0 := by
    unfold f
    rcases point_mem x a j k l with h|h
    · exact h.symm ▸ hx
    exact h.symm ▸ ha l
  have hn : ∀ k, dets R k≠0 := by
    rintro (_|k)
    · exact one_ne_zero
    exact nz
  have ht := fun z => mem_bddHeight.mp (M.ht z)
  have hd : ∃ l : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ l := ⟨_,fun _ => le_rfl⟩
  have pos (y : K) (h : y≠0) : ∀ᶠ n in u, (φ y).rep n≠0 :=
    mk_ne_zero.mp (by rw [mk_rep]; exact (map_ne_zero φ).mpr h)
  have an : ∀ᶠ n in u, ∀ l, (φ (a l)).rep n≠0 :=
    eventually_all.mpr fun l => pos _ (ha l)
  have ts := Tiny.sum M.lim Finset.univ (fun l n => cost ((φ (a l)).rep n)) (fun l _ => sa l)
  have cnt := (Tiny.const M.lim (charge ℚ ℚ)).add ts
  intro ε he
  have he' : 0<ε/2 := by positivity
  have bound := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd M.lim (cheap_Q M.lim) ht b f hf (dets R)
    (jac_points x a j b hb R (fun _ => hr)) hn he'
  filter_upwards [an,pos x hx,(eval_quot φ).one,bound,cnt _ he']
    with n nc nx no nb nt
  have eF (k l) : (φ (f k l)).rep n =
      points ((φ x).rep n) (fun t => (φ (a t)).rep n) j k l := by
    cases k with
    | none => rfl
    | some k => by_cases h : l=j k <;> simp [f,points,h]
  have eJ (k) : (φ (dets R k)).rep n=dets (fun _ : Unit => (φ r).rep n) k := by
    cases k with
    | none => exact no
    | some => rfl
  have z := arch_bound nx _ nc i _ _ eF eJ nb
  linarith only [z,nt]

#print axioms log_size
end
end SigmaSum

/-! Track the real size up to a negligible loss during elimination. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
def ReBound (u : Ultrafilter ℕ) (H T : ℕ → ℝ) (x : U u) :=
  Tiny u H (fun i => size (x.rep i)-T i)

def Soft (u : Ultrafilter ℕ) (H : ℕ → ℝ) (x : U u) :=
  Tiny u H (fun i => size (x.rep i))

variable {p q : U u} {T : ℕ → ℝ}

lemma rb_mk {a : ℕ → ℚ} :
    ReBound u H T (liftQ u a) ↔ Tiny u H (fun i => size (a i)-T i) := by
  unfold ReBound Tiny
  exact forall_congr' fun _ => forall_congr' fun _ =>
    eventually_congr ((eventually_rep_mk u a).mono fun _ h => by simp only [liftQ,h])

lemma soft_mk {a : ℕ → ℚ} :
    Soft u H (liftQ u a) ↔ Tiny u H (fun i => size (a i)) := by
  unfold Soft Tiny
  exact forall_congr' fun _ => forall_congr' fun _ =>
    eventually_congr ((eventually_rep_mk u a).mono fun _ h => by simp only [liftQ,h])

lemma soft_little (hh : Tendsto H u atTop) (h : p∈little hh) : Soft u H p :=
  ((mem_little.mp h).mul hh (by norm_num : (0:ℝ)≤2)).mono (.of_forall fun _ => size_le _)

lemma Soft.sub (hh : Tendsto H u atTop) (hp : Soft u H p) (hq : Soft u H q) :
    Soft u H (p-q) := by
  rw [←mk_rep p,←mk_rep q,←map_sub]
  apply soft_mk.mpr
  refine ((Tiny.const hh (log 2)).add (Tiny.add hp hq)).mono ?_
  refine .of_forall fun i => (size_sub _ _).trans (add_le_add le_rfl ?_)
  exact max_le (le_add_of_nonneg_right (size_nn _)) (le_add_of_nonneg_left (size_nn _))

lemma ReBound.mul (hp : ReBound u H T p) (hq : Soft u H q) : ReBound u H T (p*q) := by
  rw [←mk_rep p,←mk_rep q,←map_mul]
  apply rb_mk.mpr
  refine (Tiny.add hp hq).mono (.of_forall ?_)
  intro i
  change size (p.rep i*q.rep i)-T i ≤ size (p.rep i)-T i+size (q.rep i)
  linarith only [size_mul (p.rep i) (q.rep i)]

lemma last_bound (hp : ReBound u H T p) (wp : Whole u H p) (wy : Whole u H (q*p))
    (nz : p≠0) : Tiny u H (fun i => den (q.rep i)-T i) := by
  have ne : ∀ᶠ i in u,p.rep i≠0 := mk_ne_zero.mp (by rwa [mk_rep])
  have me : ∀ᶠ i in u,(q*p).rep i=q.rep i*p.rep i :=
    (mk_eq_iff (x:=fun i => q.rep i*p.rep i) (y:=q*p)).mp
      (by change liftQ u (q.rep*p.rep)=_;rw [map_mul];simp [liftQ,mk_rep]) |>.mono
        (fun _ e => e.symm)
  refine ((Tiny.add hp wp).add wy).mono ?_
  filter_upwards [ne,me] with i h e
  rw [e]
  have w := den_mul (q.rep i*p.rep i) (p.rep i)⁻¹
  rw [mul_inv_cancel_right₀ h] at w
  linarith only [w,den_inv (p.rep i)]

#print axioms rb_mk
#print axioms soft_mk
#print axioms soft_little
#print axioms Soft.sub
#print axioms ReBound.mul
#print axioms last_bound
end
end SigmaSum

/-! Ordinary differentiation separates a nonintegral sparse term from a nonzero input with negligible denominator. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
variable [Algebra.EssFiniteType ℚ K] [Fintype I] [DecidableEq I]
variable (M : Model H φ) (B : LogBasis H φ b)

variable {T : ℕ → ℝ} {a : K}
def weight (b : Basis I K Ω[K⁄ℚ]) (i : I) (x : K) := b.repr (dlog ℚ x) i

omit [Algebra.EssFiniteType ℚ K] [Fintype I] [DecidableEq I] in
lemma factor (b : Basis I K Ω[K⁄ℚ]) (i : I) (hx : x≠0) :
    b.coord i (D ℚ K x)=x*weight b i x := by
  rw [weight,dlog,map_smul,Finsupp.smul_apply,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ hx,one_mul]
  rfl

include M B in
lemma soft_weight (i : I) (hx : x≠0) : Soft u H (φ (weight b i x)) := by
  by_cases e : weight b i x=0
  · rw [e,map_zero]; exact soft_little M.lim (zero_mem _)
  exact log_size M B hx i rfl e

include B in
theorem remove (G : Adapted M.L b) (hx : x≠0)
    (wx : Whole u H (φ x)) (ub : ReBound u H T (φ x))
    (ha : a≠0) (wa : ¬Whole u H (φ a)) (sa : Sparse u H (φ a)) :
    ∃ i, (∀ t∈M.L,b.repr (D ℚ K t) i=0) ∧
      let y := b.coord i (D ℚ K x)-weight b i a*x
      y≠0 ∧ Whole u H (φ y) ∧ ReBound u H T (φ y) := by
  have ne : x/a∉M.L := by
    intro h
    apply wa
    have l := whole_little M.lim (M.mem_L.mp (inv_mem h))
    rw [inv_div,map_div₀] at l
    have p := l.mul wx
    rwa [div_mul_cancel₀ (φ a) ((map_ne_zero φ).mpr hx)] at p
  obtain ⟨i,hi,diff⟩ := separated M G hx ha ne
  have w := M.mem_L.mpr (B.coeff M ha sa i)
  refine ⟨i,hi,?_⟩
  dsimp only
  refine ⟨?_,operate M B _ _ w wx,?_⟩
  · rw [factor b i hx,mul_comm (weight b i a),←mul_sub]
    exact mul_ne_zero hx (sub_ne_zero.mpr diff)
  rw [factor b i hx,mul_comm (weight b i a),←mul_sub,map_mul,map_sub]
  exact ub.mul ((soft_weight M B i hx).sub M.lim (soft_weight M B i ha))

#print axioms factor
#print axioms soft_weight
#print axioms remove
end
end SigmaSum

/-! Eliminate all sparse terms with substantial denominators while retaining a nonzero input of controlled size. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
variable [Algebra.EssFiniteType ℚ K] [Fintype I] [DecidableEq I]
variable (M : Model H φ) (B : LogBasis H φ b)

variable {T : ℕ → ℝ} {W : A → K}

omit [Algebra.EssFiniteType ℚ K] [Fintype I] [DecidableEq I] in
lemma operate_sum {E : IntermediateField ℚ K} (i : I)
    (hi : ∀ w∈E,b.repr (D ℚ K w) i=0) (hz : z≠0) (hn : ∀ j,W j≠0)
    (s : Finset A) (c : A → K) (hc : ∀ j,c j∈E) (t : K) :
    b.coord i (D ℚ K (z*(x+∑ j∈s,c j*W j))) -
      (weight b i z+t)*(z*(x+∑ j∈s,c j*W j)) =
    z*((b.coord i (D ℚ K x)-t*x)+∑ j∈s,(weight b i (W j)-t)*c j*W j) := by
  have e : b.coord i (D ℚ K (∑ j∈s,c j*W j)) - t*(∑ j∈s,c j*W j) =
      ∑ j∈s,(weight b i (W j)-t)*c j*W j := by
    rw [map_sum,map_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [eigen i hi (hc j) (hn j)]
    unfold weight
    ring
  rw [←e,Derivation.leibniz,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    factor b i hz,map_add,map_add]
  ring

include B in
theorem chain (G : Adapted M.L b) (hz : z≠0) (sz : Sparse u H (φ z))
    (hn : ∀ j,W j≠0) (sn : ∀ j,Sparse u H (φ (W j)))
    (wn : ∀ j,¬Whole u H (φ (W j)))
    (s : Finset A) (c : A → K) (hc : ∀ j,c j∈M.L)
    (hx : x≠0) (wx : Whole u H (φ x)) (ub : ReBound u H T (φ x))
    (w : Whole u H (φ (z*(x+∑ j∈s,c j*W j)))) :
    Tiny u H (fun n => den ((φ z).rep n)-T n) := by
  induction s using Finset.induction_on generalizing x c with
  | empty =>
    rw [Finset.sum_empty,add_zero,map_mul] at w
    exact last_bound ub wx w ((map_ne_zero φ).mpr hx)
  | @insert a s ha ih =>
    obtain ⟨i,hi,ne,whole,small⟩ := remove M B G hx wx ub (hn a) (wn a) (sn a)
    have wt (j) : weight b i (W j)∈M.L := M.mem_L.mpr (B.coeff M (hn j) (sn j) i)
    let d := fun j => (weight b i (W j)-weight b i (W a))*c j
    have hd (j) : d j∈M.L := mul_mem (sub_mem (wt j) (wt a)) (hc j)
    refine ih d hd ne whole small ?_
    have ws : weight b i z∈M.L := M.mem_L.mpr (B.coeff M hz sz i)
    have q := operate M B i _ (add_mem ws (wt a)) w
    rw [operate_sum i hi hz hn _ c hc,Finset.sum_insert ha,sub_self,zero_mul,zero_mul,zero_add] at q
    exact q

#print axioms operate_sum
#print axioms chain
end
end SigmaSum

/-! A local estimate with two logarithmic coordinates and a common log basis for the other columns. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
lemma uncharge (v : FinPlace ℚ) {x : ℚ} (hx : x≠0) :
    log (v.abv x)+fee x v.place ≤ 2*localDen x v.place := by
  have e : fee x v.place ≤ |log (v.abv x)| := by
    by_cases h : v.abv x=1
    · rw [fee_zero h];exact abs_nonneg _
    exact (penalty_le ..).trans ((Transfer.step_ticks v.place x).le_abs_log (v.abv.pos hx) h)
  change _ ≤ 2*max 0 (log (v.abv x))
  rcases le_total (log (v.abv x)) 0 with h|h
  · rw [max_eq_left h]
    rw [abs_of_nonpos h] at e
    linarith
  rw [max_eq_right h]
  rw [abs_of_nonneg h] at e
  linarith

lemma extra [Fintype I] {q : ℚ} {a : I → ℚ}
    (v : Place ℚ) (f : Option I → ℚ) (l : f none=q) (r : ∀ i, f (some i)=a i) :
    penalty v f ≤ fee q v+∑ i, fee (a i) v := by
  have u := fee_le_sum (1:ℚ) f f (fun _ => Or.inr rfl) v
  rw [fee_zero (by rw [map_one]),zero_add,Fintype.sum_option,l] at u
  simpa only [r] using u

def profit (x y z : ℚ) (v : Place ℚ) :=
  localDen z v - arch v (size x) - 2*localDen x v - 2*localDen y v

lemma compare_local [Fintype I] {x y z : ℚ} (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (a : I → ℚ) (F : Bool → Option I → ℚ) (J : Bool → ℚ)
    (hf : ∀ j,F j none=side x y j) (ha : ∀ j i, F j (some i)=a i)
    (hj : ∀ j,J j=side (1/x) (z/y) j) (v : Place ℚ) :
    ∃ k, profit x y z v - ∑ i, fee (a i) v ≤ log (v.abv (J k))-penalty v (F k) := by
  cases v with
  | inf v =>
    refine ⟨false,?_⟩
    have p : penalty (.inf v) (F false)=0 := le_antisymm (penalty_le _ _) (penalty_nonneg _ _)
    unfold profit
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),localDen,localDen,localDen,
      hj,side,p,one_div,map_inv₀,Real.log_inv,real_log]
    linarith only [show log (x:ℝ)≤ size x from le_max_right ..,
      Finset.sum_nonneg (s:=Finset.univ) (fun i _ => fee_nn (a i) (.inf v))]
  | fin v =>
    unfold profit
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h)),
      sub_zero,Place.abv_fin]
    have e (k) := extra (a:=a) v.place (F k) (hf k) (ha k)
    rcases le_total (log (v.abv z)) 0 with h|h
    · refine ⟨false,?_⟩
      rw [hj,side,one_div,map_inv₀,Real.log_inv,localDen,max_eq_left h]
      have w := e false
      rw [side] at w
      linarith only [uncharge v hx,w,ld_nn y (.fin v)]
    refine ⟨true,?_⟩
    rw [hj,side,map_div₀,Real.log_div (v.abv.pos hz).ne' (v.abv.pos hy).ne',
      localDen,max_eq_right h]
    have w := e true
    rw [side] at w
    linarith only [uncharge v hy,w,ld_nn x (.fin v)]

#print axioms uncharge
#print axioms extra
#print axioms compare_local
end
end SigmaSum

/-! Summing the two-coordinate estimate over all places. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
lemma compare_total [Fintype I] {x y z : ℚ} (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (a : I → ℚ) (an : ∀ i,a i≠0) (F : Bool → Option I → ℚ) (J : Bool → ℚ)
    (hf : ∀ j,F j none=side x y j) (ha : ∀ j i,F j (some i)=a i)
    (hj : ∀ j,J j=side (1/x) (z/y) j)
    {L : ℝ} (h : ∀ sel : Place ℚ → Bool, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (J (sel v))) - penalty v (F (sel v))) ≤ L) :
    den z - size x - 2*den x - 2*den y ≤ L + ∑ i, cost (a i) := by
  choose sel hs using compare_local hx hy hz a F J hf ha hj
  have hn (k i) : F k i ≠ 0 := by
    cases i with
    | none =>
      rw [hf]
      cases k
      · exact hx
      · exact hy
    | some i => rw [ha];exact an i
  have hm : HasMean (fun v : Place ℚ => log (v.abv (J (sel v))) - penalty v (F (sel v)))
      (∑ᶠ v : Place ℚ, v.weight * (log (v.abv (J (sel v))) - penalty v (F (sel v)))) :=
    ⟨(finiteSupport_log J sel).sub (finiteSupport_penalty hn sel),rfl⟩
  have s := hasMean_sum (s:=Finset.univ) (f:=fun i => fee (a i))
    (m:=fun i => cost (a i)) (fun i _ => fee_mean (an i))
  have w : HasMean (profit x y z) (den z-size x-2*den x-2*den y) :=
    (((den_mean z).sub (hasMean_arch _)).sub ((den_mean x).const_mul _)).sub
      ((den_mean y).const_mul _)
  exact sub_le_iff_le_add.mp (((w.sub s).le hm hs).trans (h sel))

omit [CharZero K] in
lemma ratio_eval (φ : K →+* U u) (a b : K) :
    ∀ᶠ i in u, (φ (a/b)).rep i = (φ a).rep i/(φ b).rep i := by
  rw [map_div₀]
  have eq : liftQ u ((φ a).rep/(φ b).rep) = φ a/φ b := by
    rw [div_eq_mul_inv,map_mul,div_eq_mul_inv]
    simp only [liftQ,mk_inv,mk_rep]
  exact (mk_eq_iff.mp eq).mono fun _ h => h.symm

#print axioms compare_total
#print axioms ratio_eval
end
end SigmaSum

/-! If the input contributes an independent differential, switch columns between the input and output. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
variable [Algebra.EssFiniteType ℚ K] [Fintype I] [DecidableEq I]
variable {a : A → K} {m : I → A} {F : Basis (Option I) K Ω[K⁄ℚ]}
variable {T : ℕ → ℝ}

theorem free (M : Model H φ) (f : Frame x a m F)
    (sp : ∀ j,Sparse u H (φ (a (m j)))) (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (dy : column F (D ℚ K y)=z) (wx : Whole u H (φ x))
    (wy : Whole u H (φ y)) (ub : ReBound u H T (φ x)) :
    Tiny u H (fun i => den ((φ z).rep i)-T i) := by
  let g := fun k => chart a m (side x y k)
  let w := side (1/x) (z/y)
  have hg (k j) : g k j≠0 := by
    cases j with
    | none =>
      cases k
      · exact hx
      · exact hy
    | some j => exact f.nz j
  have hw (k) : w k=F.det (fun j => dlog ℚ (g k j)) := by
    unfold g w
    rw [f.jac]
    cases k
    · rw [side,side,f.dy]
    · rw [side,side,dy]
  have hn (k) : w k≠0 := by
    cases k
    · exact div_ne_zero one_ne_zero hx
    · exact div_ne_zero hz hy
  have ht := fun z => mem_bddHeight.mp (M.ht z)
  have hd : ∃ l : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ l := ⟨_,fun _ => le_rfl⟩
  have pos (q : K) (h : q≠0) : ∀ᶠ n in u, (φ q).rep n≠0 :=
    mk_ne_zero.mp (by rw [mk_rep];exact (map_ne_zero φ).mpr h)
  have an : ∀ᶠ n in u, ∀ l, (φ (a (m l))).rep n≠0 :=
    eventually_all.mpr fun l => pos _ (f.nz l)
  have fee := Tiny.sum M.lim Finset.univ (fun l n => cost ((φ (a (m l))).rep n)) (fun l _ => sp l)
  have two : (0:ℝ)≤2 := by norm_num
  have cnt := ((((Tiny.const M.lim (charge ℚ ℚ)).add fee).add
    (Tiny.mul M.lim wx two)).add (Tiny.mul M.lim wy two)).add ub
  intro ε he
  have he' : 0<ε/2 := by positivity
  have bound := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd M.lim (cheap_Q M.lim) ht F g hg w hw hn he'
  filter_upwards [an,pos x hx,pos y hy,pos z hz,(eval_quot φ).one,ratio_eval φ 1 x,
    ratio_eval φ z y,bound,cnt _ he'] with n nc nx ny nz no ne nf nb nt
  have eF (k) : (φ (g k none)).rep n=side ((φ x).rep n) ((φ y).rep n) k := by
    cases k <;> rfl
  have eA (k j) : (φ (g k (some j))).rep n=(φ (a (m j))).rep n := rfl
  have eJ (k) : (φ (w k)).rep n=side (1/(φ x).rep n) ((φ z).rep n/(φ y).rep n) k := by
    cases k
    · rw [no] at ne;exact ne
    · exact nf
  have r := compare_total nx ny nz _ nc (fun k j => (φ (g k j)).rep n) _ eF eA eJ nb
  linarith only [r,nt]

#print axioms free
end
end SigmaSum

/-! The denominator bound with or without an independent input. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
variable [Algebra.EssFiniteType ℚ K] [Finite A]
variable {T : ℕ → ℝ} (M : Model H φ)

omit [Algebra.EssFiniteType ℚ K] [Finite A] in
lemma total_span (a : A → K) (gen : IntermediateField.adjoin ℚ (insert x (Set.range a))=⊤)
    (h : D ℚ K x∈dSpan ℚ (Set.range a)) :
    dSpan ℚ ((M.L : Set K) ∪ Set.range a) = ⊤ := by
  have full : dSpan ℚ (insert x (Set.range a))=⊤ :=
    dSpan_eq_top.mpr (by rw [gen];exact top_unique (IntermediateField.le_acl _))
  apply top_unique
  rw [←full]
  apply Submodule.span_le.mpr
  rintro _ ⟨y,v,rfl⟩
  have le : dSpan ℚ (Set.range a) ≤ dSpan ℚ ((M.L : Set K) ∪ Set.range a) :=
    Submodule.span_mono (Set.image_mono Set.subset_union_right)
  rcases v with rfl|v
  · exact le h
  exact le (D_mem_dSpan v)

include M in
theorem dichotomy (a : Option A → K)
    (gen : IntermediateField.adjoin ℚ (insert x (Set.range a))=⊤)
    (nz : ∀ j, a j≠0) (sp : ∀ j,Sparse u H (φ (a j)))
    (wn : ∀ j,¬Whole u H (φ (a (some j)))) (s : Finset A)
    (hx : x≠0) (wx : Whole u H (φ x)) (ub : ReBound u H T (φ x))
    (wy : Whole u H (φ (a none*(x+∑ j∈s,a (some j))))) :
    Tiny u H (fun i => den ((φ (a none)).rep i)-T i) := by
  by_cases h : D ℚ K x∈dSpan ℚ (Set.range a)
  · have cheap : ∀ y∈Set.range a,y≠0 → Sparse u H (φ y) := by
      rintro _ ⟨k,rfl⟩ _
      exact sp k
    obtain ⟨I,_,b,B,G⟩ := adapted M (Set.range a) cheap (total_span M a gen h)
    apply chain M B G (nz none) (sp none) (fun j => nz (some j)) (fun j => sp (some j))
      wn s (fun _ => 1) (fun _ => one_mem _) hx wx ub
    simpa only [one_mul] using wy
  obtain ⟨I,_,m,b,f⟩ := frame x a h gen
  let y := a none*(x+∑ j∈s,a (some j))
  have eq : column b (D ℚ K y)=a none := by
    have zero : column b (D ℚ K (∑ j∈s,a (some j)))=0 := by
      rw [map_sum,map_sum]
      exact Finset.sum_eq_zero fun j _ => f.dc _
    unfold y
    rw [Derivation.leibniz,map_add,map_smul,map_smul,map_add,map_add,
      f.dy,zero,f.dc,add_zero,smul_zero,add_zero,smul_eq_mul,mul_one]
  have ne : y≠0 := by
    intro e
    rw [e,map_zero,map_zero] at eq
    exact nz none eq.symm
  exact free M f (fun i => sp (m i)) hx ne (nz none) eq wx wy ub

#print axioms total_span
#print axioms dichotomy
end
end SigmaSum

/-! A denominator estimate for a translated rational input with a finite sum of sparse fractions. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
theorem estimate [Finite A] (hh : Tendsto H u atTop) {T : ℕ → ℝ}
    {x z : U u} {W : A → U u}
    (hx : x≠0) (bx : x∈small hh) (wx : Whole u H x) (ub : ReBound u H T x)
    (hz : z≠0) (bz : z∈small hh) (sz : Sparse u H z)
    (nz : ∀ j,W j≠0) (bd : ∀ j,W j∈small hh)
    (sp : ∀ j,Sparse u H (W j)) (wn : ∀ j,¬Whole u H (W j))
    (s : Finset A) (wy : Whole u H (z*(x+∑ j∈s,W j))) :
    Tiny u H (fun i => den (z.rep i)-T i) := by
  let v := fun j : Option A => j.elim z W
  have vh : ∀ j,v j∈small hh := by
    rintro (_|k)
    · exact bz
    exact bd k
  obtain ⟨K,_,_,_,φ,p,a,ep,ea,M,gen⟩ := makeModel hh x v bx vh
  have eq : φ (a none)=z := ea none
  have ew (j) : φ (a (some j))=W j := ea (some j)
  have hn (j) : a j≠0 := by
    rw [←map_ne_zero φ]
    cases j with
    | none => rwa [eq]
    | some j => rw [ew];exact nz j
  have sw (j) : Sparse u H (φ (a j)) := by
    cases j with
    | none => rwa [eq]
    | some j => rw [ew];exact sp j
  have now (j) : ¬Whole u H (φ (a (some j))) := by rw [ew];exact wn j
  rw [←eq]
  apply dichotomy M a gen hn sw now s
  · rwa [←map_ne_zero φ,ep]
  · rwa [ep]
  · rwa [ep]
  simpa only [map_mul,map_add,map_sum,ep,eq,ew] using wy

#print axioms estimate
end
end SigmaSum

/-! Products and quotients of rational sequences with negligible prime support. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
variable {p q : U u}

lemma cost_mul {a b : ℚ} (ha : a≠0) (hb : b≠0) : cost (a*b)≤ cost a+cost b := by
  apply (fee_mean (mul_ne_zero ha hb)).le ((fee_mean ha).add (fee_mean hb))
  intro v
  by_cases x : v.abv a=1
  · by_cases y : v.abv b=1
    · rw [fee_zero (by rw [map_mul,x,y,one_mul])]
      exact add_nonneg (fee_nn ..) (fee_nn ..)
    exact (penalty_le ..).trans ((fee_eq y).symm.le.trans (le_add_of_nonneg_left (fee_nn ..)))
  exact (penalty_le ..).trans ((fee_eq x).symm.le.trans (le_add_of_nonneg_right (fee_nn ..)))

lemma cost_inv {a : ℚ} (ha : a≠0) : cost a⁻¹≤ cost a := by
  apply (fee_mean (inv_ne_zero ha)).le (fee_mean ha)
  intro v
  by_cases x : v.abv a=1
  · rw [fee_zero (by rw [map_inv₀,x,inv_one])]
    exact fee_nn ..
  exact (penalty_le ..).trans (fee_eq x).symm.le

lemma ne_rep (hp : p≠0) : ∀ᶠ i in u,p.rep i≠0 := mk_ne_zero.mp (by rwa [mk_rep])

lemma times (hp : p≠0) (hq : q≠0) (a : Sparse u H p) (b : Sparse u H q) :
    Sparse u H (p*q) := by
  rw [←mk_rep p,←mk_rep q,←map_mul]
  apply sparse_mk.mpr
  exact (Tiny.add a b).mono ((ne_rep hp).and (ne_rep hq) |>.mono
    fun _ h => cost_mul h.1 h.2)

lemma divide (hp : p≠0) (hq : q≠0) (a : Sparse u H p) (b : Sparse u H q) :
    Sparse u H (p/q) := by
  rw [div_eq_mul_inv]
  apply times hp (inv_ne_zero hq) a
  rw [←mk_rep q,←mk_inv]
  exact sparse_mk.mpr (Tiny.mono b ((ne_rep hq).mono fun _ h => cost_inv h))

lemma log_den {a d : ℕ → ℕ} (ap : ∀ i,0< a i) (dp : ∀ i,0< d i)
    (co : ∀ i,(d i).Coprime (a i)) :
    ∀ᶠ i in u, log (d i:ℝ) ≤ den ((N u a/N u d).rep i) := by
  have h : liftQ u (fun i => (a i:ℚ)/d i) = N u a/N u d := by
    change liftQ u ((fun i => (a i:ℚ))/(fun i => (d i:ℚ)))=_
    rw [div_eq_mul_inv,map_mul,div_eq_mul_inv]
    simp only [N,liftQ,mk_inv]
  filter_upwards [mk_eq_iff.mp h] with i e
  rw [←e]
  exact den_ratio (dp i) (ap i) (co i)

#print axioms cost_mul
#print axioms cost_inv
#print axioms ne_rep
#print axioms times
#print axioms divide
#print axioms log_den
end
end SigmaSum

/-! Absorb terms of negligible height into the input and discard zero terms. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
variable {T : ℕ → ℝ} {p q : U u}
lemma Soft.neg (h : Soft u H p) : Soft u H (-p) := by
  rw [←mk_rep p,←map_neg]
  apply soft_mk.mpr
  exact Tiny.mono h (.of_forall fun _ => by simp [size])

lemma ReBound.add (hh : Tendsto H u atTop) (nn : ∀ i, 0≤ T i)
    (hp : ReBound u H T p) (hq : Soft u H q) : ReBound u H T (p+q) := by
  rw [←sub_neg_eq_add,←mk_rep p,←mk_rep (-q),←map_sub]
  apply rb_mk.mpr
  intro ε he
  have l : 0<ε/2 := by positivity
  filter_upwards [hp _ l,hq.neg _ l,Tiny.const hh (log 2) _ l] with i a b c
  have d := size_sub (p.rep i) ((-q).rep i)
  simp only [Pi.sub_apply]
  rcases le_total (size (p.rep i)) (size ((-q).rep i)) with h|h
  · rw [max_eq_right h] at d; linarith only [b,c,d,nn i]
  rw [max_eq_left h] at d; linarith only [a,c,d]

lemma estimate_on (hh : Tendsto H u atTop) {W : A → U u}
    (hp : p≠0) (bp : p∈small hh) (wp : Whole u H p) (ub : ReBound u H T p)
    (hq : q≠0) (bq : q∈small hh) (sq : Sparse u H q)
    (s : Finset A)
    (hv : ∀ j∈s,W j≠0 → W j∈small hh ∧ Sparse u H (W j) ∧ ¬Whole u H (W j))
    (wy : Whole u H (q*(p+∑ j∈s,W j))) :
    Tiny u H (fun i => den (q.rep i)-T i) := by
  let t := s.filter fun j => W j≠0
  have tn (j : t) : W j≠0 := (Finset.mem_filter.mp j.property).2
  have tm (j : t) := hv j (Finset.mem_filter.mp j.property).1 (tn j)
  refine estimate (A:=↥t) (W:=fun j => W j) hh hp bp wp ub hq bq sq tn
    (fun j => (tm j).1) (fun j => (tm j).2.1) (fun j => (tm j).2.2) Finset.univ ?_
  have e : ∑ j∈t,W j=∑ j∈s,W j := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj no
    by_contra ne
    exact no (Finset.mem_filter.mpr ⟨hj,ne⟩)
  rwa [Finset.sum_coe_sort,e]

theorem absorb [Fintype A] (hh : Tendsto H u atTop) (nn : ∀ i,0≤ T i)
    {W : A → U u} (bp : p∈small hh) (wp : Whole u H p) (ub : ReBound u H T p)
    (hq : q≠0) (bq : q∈small hh) (sq : Sparse u H q) (s : Finset A)
    (cheap : ∀ j∈s,W j∈little hh) (hp : p+∑ j∈s,W j≠0)
    (hv : ∀ j,j∉s → W j≠0 → W j∈small hh ∧ Sparse u H (W j) ∧ ¬Whole u H (W j))
    (wy : Whole u H (q*(p+∑ j,W j))) :
    Tiny u H (fun i => den (q.rep i)-T i) := by
  have c := sum_mem cheap
  refine estimate_on hh hp (add_mem bp (little_le hh c))
    (wp.add (whole_little hh c)) (ub.add hh nn (soft_little hh c)) hq bq sq
    (W:=W) (Finset.univ \ s) (fun j hj => hv j (Finset.mem_sdiff.mp hj).2) ?_
  rw [add_assoc,add_comm (∑ j∈s,W j),Finset.sum_sdiff (Finset.subset_univ s)]
  exact wy

#print axioms Soft.neg
#print axioms ReBound.add
#print axioms estimate_on
#print axioms absorb
end
end SigmaSum

/-! A rational congruence with finitely many correction terms and an initial segment noncancellation condition. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
structure Data (A : Type) where
  M : ℕ
  S : ℕ
  X : ℕ
  Y : ℕ
  a : ℕ
  d : ℕ
  p : A → ℕ
  q : A → ℕ
  c : A → ℚ

def Fits (M S n : ℕ) := 0< n ∧ n≤ M ∧ rad n≤ S

def Data.term (P : Data A) (j : A) := P.c j*((P.p j:ℚ)/P.q j)
def Data.start (P : Data A) (s : Finset A) := (P.X:ℚ)+∑ j∈s,P.term j

def Down (q : A → ℕ) (s : Finset A) := ∀ i∈s,∀ j,q j≤ q i → j∈s

structure Good [Fintype A] (P : Data A) : Prop where
  base : 2≤ P.S
  input : 0< P.X ∧ P.X≤ P.M
  top : Fits P.M P.S P.a
  bot : Fits P.M P.S P.d
  red : P.d.Coprime P.a
  num : ∀ j,Fits P.M P.S (P.p j)
  denom : ∀ j,Fits P.M P.S (P.q j)
  unit : ∀ j,P.p j≤ P.q j
  cop : ∀ j,(P.q j).Coprime (P.p j)
  coeff : ∀ j,height (P.c j)≤ log (P.S:ℝ)
  nonzero : ∀ s,Down P.q s → P.start s≠0
  eq : (P.a:ℚ)/P.d*P.start Finset.univ=P.Y

def cap (P : ℕ → Data A) (i : ℕ) := log ((P i).M:ℝ)
def budget (P : ℕ → Data A) (i : ℕ) := log ((P i).S:ℝ)
def target (P : ℕ → Data A) (i : ℕ) := log ((P i).X:ℝ)
def topLog (P : ℕ → Data A) (i : ℕ) := log ((P i).d:ℝ)

variable {P : ℕ → Data A}

lemma level (l : Tendsto (cap P) u atTop) (h : Tiny u (cap P) (budget P))
    {f : ℕ → ℕ} (w : ∀ i,Fits (P i).M (P i).S (f i)) :
    N u f≠0 ∧ N u f∈small l ∧ Sparse u (cap P) (N u f) := by
  have pos := fun i => (w i).1
  refine ⟨N_ne u pos,bounded_input l pos (fun i => log_le_nat (pos i) (w i).2.1),?_⟩
  apply sparse_mk.mpr
  exact h.mono (.of_forall fun i => (cost_rad (pos i)).trans
    (log_le_nat (Nat.radical_pos _) (w i).2.2))

lemma part {a d : ℕ → ℕ} (l : Tendsto H u atTop)
    (ap : ∀ i,0< a i) (dp : ∀ i,0< d i) (lt : ∀ᶠ i in u,a i≤ d i)
    (h : N u d∈little l) : N u a∈little l :=
  (littleN ap).mpr (((littleN dp).mp h).mono (lt.mono fun i e => log_le_nat (ap i) e))

lemma outside_frac {a d : ℕ → ℕ} (l : Tendsto H u atTop)
    (ap : ∀ i,0< a i) (dp : ∀ i,0< d i) (co : ∀ i,(d i).Coprime (a i))
    (big : N u d∉little l) {c : U u} (ch : c∈little l) (nz : c≠0) :
    ¬Whole u H (c*(N u a/N u d)) := by
  intro w
  have y := (whole_little l (inv_mem ch)).mul w
  rw [inv_mul_cancel_left₀ nz] at y
  exact big ((littleN dp).mpr (Tiny.mono y (log_den ap dp co)))

#print axioms level
#print axioms part
#print axioms outside_frac
end
end SigmaSum

/-! Lift the equation and split the corrections by the actual size of their denominators. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
def denSeq (u : Ultrafilter ℕ) (P : ℕ → Data A) (j : A) := N u (fun i => (P i).q j)
def numSeq (u : Ultrafilter ℕ) (P : ℕ → Data A) (j : A) := N u (fun i => (P i).p j)
def cfSeq (u : Ultrafilter ℕ) (P : ℕ → Data A) (j : A) := liftQ u (fun i => (P i).c j)
def terms (u : Ultrafilter ℕ) (P : ℕ → Data A) (j : A) :=
  cfSeq u P j*(numSeq u P j/denSeq u P j)

lemma frac_eq (u : Ultrafilter ℕ) (a d : ℕ → ℕ) :
    N u a/N u d = liftQ u (fun i => (a i:ℚ)/d i) := by
  change _=liftQ u ((fun i => (a i:ℚ))/(fun i => (d i:ℚ)))
  rw [div_eq_mul_inv,div_eq_mul_inv,map_mul]
  simp only [N,liftQ,mk_inv]

lemma initial (u : Ultrafilter ℕ) (P : ℕ → Data A) (s : Finset A) :
    N u (fun i => (P i).X) + ∑ j∈s,terms u P j = liftQ u (fun i => (P i).start s) := by
  unfold terms cfSeq numSeq denSeq
  simp_rw [frac_eq,←map_mul]
  rw [←map_sum,N,←map_add]
  apply congrArg
  funext i
  simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply,Data.start,Data.term]

variable {P : ℕ → Data A} [Fintype A]
variable (g : ∀ i, Good (P i)) (l : Tendsto (cap P) u atTop)
variable (h : Tiny u (cap P) (budget P))

include g in
lemma output (u : Ultrafilter ℕ) :
    N u (fun i => (P i).a)/N u (fun i => (P i).d)*
      (N u (fun i => (P i).X)+∑ j,terms u P j)=N u (fun i => (P i).Y) := by
  rw [initial,frac_eq,←map_mul,N]
  exact congrArg (liftQ u) (funext fun i => (g i).eq)

def selected (P : ℕ → Data A) (l : Tendsto (cap P) u atTop) :=
  Finset.univ.filter fun j => denSeq u P j∈little l

include g in
lemma downward : ∀ᶠ i in u, Down (P i).q (selected P l) := by
  unfold Down
  refine eventually_all.mpr fun j => eventually_all.mpr fun hj => eventually_all.mpr fun k => ?_
  by_cases hk : k∈selected P l
  · exact .of_forall fun _ _ => hk
  have no : ¬∀ᶠ i in u, (P i).q k≤(P i).q j := by
    intro e
    apply hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,part l (fun i => ((g i).denom k).1)
      (fun i => ((g i).denom j).1) e (Finset.mem_filter.mp hj).2⟩
  exact (Ultrafilter.eventually_not.mpr no).mono fun _ he w => (he w).elim

include g in
lemma initial_ne :
    N u (fun i => (P i).X)+∑ j∈selected P l,terms u P j≠0 := by
  rw [initial]
  exact mk_ne_zero.mpr ((downward g l).mono fun i e => (g i).nonzero _ e)

#print axioms frac_eq
#print axioms initial
#print axioms output
#print axioms downward
#print axioms initial_ne
end
end SigmaSum

/-! The only asymptotic cost is the size of the input. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
variable {P : ℕ → Data A} [Fintype A]
variable (g : ∀ i, Good (P i)) (l : Tendsto (cap P) u atTop)
variable (h : Tiny u (cap P) (budget P))

include g h in
lemma cf_little (j : A) : cfSeq u P j∈little l :=
  lift_little.mpr (h.mono (.of_forall fun i => (g i).coeff j))

include g h in
lemma cheap_part (j : A) (hj : j∈selected P l) : terms u P j∈little l := by
  have e := (Finset.mem_filter.mp hj).2
  have p : numSeq u P j∈little l := part l (fun i => ((g i).num j).1)
    (fun i => ((g i).denom j).1) (.of_forall fun i => (g i).unit j) e
  exact mul_mem (cf_little g l h j) (div_mem p e)

include g h in
lemma large_part (j : A) (hj : j∉selected P l) (hn : terms u P j≠0) :
    terms u P j∈small l ∧ Sparse u (cap P) (terms u P j) ∧ ¬Whole u (cap P) (terms u P j) := by
  have m := cf_little g l h j
  obtain ⟨p,pb,ps⟩ := level l h (fun i => (g i).num j)
  obtain ⟨q,qb,qs⟩ := level l h (fun i => (g i).denom j)
  have cn : cfSeq u P j≠0 := left_ne_zero_of_mul hn
  have dh : denSeq u P j∉little l := fun t => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩)
  exact ⟨mul_mem (little_le l m) (div_mem pb qb),
    times cn (div_ne_zero p q) (sparse_of_little l m cn) (divide p q ps qs),
    outside_frac l (fun i => ((g i).num j).1) (fun i => ((g i).denom j).1)
      (fun i => (g i).cop j) dh m cn⟩

include g l h in
theorem limit :
    Tiny u (cap P) (fun i => topLog P i-target P i) := by
  have xp := fun i => (g i).input.1
  have lo (i) : 0≤ target P i := Real.log_nonneg
    (by exact_mod_cast (show 1≤(P i).X from xp i))
  have xb := bounded_input l xp (fun i => log_le_nat (xp i) (g i).input.2)
  have ub : ReBound u (cap P) (target P) (N u (fun i => (P i).X)) := by
    refine rb_mk.mpr ((Tiny.const l 0).mono (.of_forall ?_))
    intro i
    rw [size,Rat.cast_natCast]
    exact sub_nonpos.mpr (max_le (lo i) le_rfl)
  obtain ⟨a,ab,as'⟩ := level l h (fun i => (g i).top)
  obtain ⟨d,db,ds⟩ := level l h (fun i => (g i).bot)
  have w := whole_nat l (fun i => (P i).Y)
  rw [←output g u] at w
  have e := absorb l lo xb (whole_nat l _) ub (div_ne_zero a d) (div_mem ab db)
    (divide a d as' ds) _ (cheap_part g l h) (initial_ne g l) (large_part g l h) w
  exact e.mono ((log_den (fun i => (g i).top.1) (fun i => (g i).bot.1)
    (fun i => (g i).red)).mono fun _ eq => sub_le_sub eq le_rfl)

#print axioms cf_little
#print axioms cheap_part
#print axioms large_part
#print axioms limit
end
end SigmaSum

/-! A uniform power bound for rational congruences with a fixed number of summands. -/

namespace SigmaSum
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I A K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {b : Basis I K Ω[K⁄ℚ]} {x y z : K}
variable {P : ℕ → Data A} [Fintype A] {r : ℕ}

def Bad (P : ℕ → Data A) (r : ℕ) := ∀ i,
  (P i).M*(P i).X^r*(P i).S^i < (P i).d^r

lemma Bad.large (g : ∀ i,Good (P i)) (h : Bad P r)
    (tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop) :
    Tendsto (cap P) u atTop := by
  have tM : Tendsto (fun i => (P i).M) u atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tl.eventually (eventually_ge_atTop (b^r))] with i hi
    have x := (g i).input.1
    have m := x.trans_le (g i).input.2
    have sm : b^r<(P i).M^r := calc
      b^r ≤ i := hi
      _ < 2^i := Nat.lt_two_pow_self
      _ ≤ (P i).S^i := Nat.pow_le_pow_left (g i).base _
      _ ≤ (P i).M*(P i).X^r*(P i).S^i := Nat.le_mul_of_pos_left _ (by positivity)
      _ < (P i).d^r := h i
      _ ≤ (P i).M^r := Nat.pow_le_pow_left (g i).bot.2.1 _
    exact le_of_not_gt fun lt => sm.not_ge (Nat.pow_le_pow_left lt.le _)
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tM)

lemma Bad.logarithms (g : ∀ i,Good (P i)) (h : Bad P r) (i : ℕ) :
    cap P i ≤ r*(topLog P i-target P i) ∧ i*budget P i≤ r*cap P i := by
  have x := (g i).input.1
  have m := x.trans_le (g i).input.2
  have p : 0<(P i).S := lt_of_lt_of_le (by decide : 0<2) (g i).base
  have w := log_le_nat (by positivity) (h i).le
  simp only [Nat.cast_mul,Nat.cast_pow] at w
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow] at w
  have mn : 0≤ cap P i := Real.log_nonneg (by exact_mod_cast (show 1≤(P i).M from m))
  have sn : 0≤ budget P i := Real.log_nonneg (by exact_mod_cast (show 1≤(P i).S from p))
  have xn : 0≤ target P i := Real.log_nonneg (by exact_mod_cast (show 1≤(P i).X from x))
  have dn : topLog P i≤ cap P i := log_le_nat (g i).bot.1 (g i).bot.2.1
  change cap P i+r*target P i+i*budget P i ≤ r*topLog P i at w
  constructor
  · linarith only [w,mul_nonneg (Nat.cast_nonneg i) sn]
  linarith only [w,mn,mul_nonneg (Nat.cast_nonneg r) xn,
    mul_le_mul_of_nonneg_left dn (Nat.cast_nonneg r)]

lemma Bad.negligible (g : ∀ i,Good (P i)) (h : Bad P r)
    (tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop) :
    Tiny u (cap P) (budget P) := by
  have hr : Tendsto (fun i : ℕ => (i:ℝ)) u atTop := tendsto_natCast_atTop_atTop.comp tl
  intro ε he
  filter_upwards [hr.eventually (eventually_gt_atTop ((r:ℝ)/ε)),
    (h.large g tl).eventually (eventually_gt_atTop 0)] with i h1 h2
  have pos : 0<(i:ℝ) := lt_of_le_of_lt (by positivity) h1
  apply le_of_mul_le_mul_left _ pos
  refine (h.logarithms g i).2.trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp h1).le h2.le

theorem uniform (A : Type) [Fintype A] (r : ℕ) :
    ∃ K : ℕ, ∀ p : Data A, Good p → p.d^r ≤ p.M*p.X^r*p.S^K := by
  by_contra! fail
  choose P g bad using fail
  change Bad P r at bad
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have l := bad.large g tl
  have t := (limit g l (bad.negligible g tl)).mul l (Nat.cast_nonneg r)
  obtain ⟨i,v,w⟩ := ((t (1/2) (by norm_num)).and (l.eventually (eventually_gt_atTop 0))).exists
  linarith only [v,w,(bad.logarithms g i).1]

#print axioms Bad.large
#print axioms Bad.logarithms
#print axioms Bad.negligible
#print axioms uniform
end
end SigmaSum
