import SigmaVojtaOrbit
import OAI.NumberTheory.Vojta.Unbounded.Transfer.MarkedPrimes
import OAI.NumberTheory.Transcendence.Fields.Disjoint

/- Based on OpenAI Math (commit 0a7d702ba75db81ba09de7600adeefcd637588c1) at Lean 4.34.1.
   Source: https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
   The proof of the moving prime-power estimate starts with Tiny.
   See transfer and direct for the applications to the sigma iteration. -/

/-! Negligible logarithmic height at a diverging scale. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical

variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

def Tiny (u : Ultrafilter ℕ) (H : ℕ → ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, f i ≤ ε * H i

variable {f g : ℕ → ℝ}

lemma Tiny.mono (h : Tiny u H f) (h' : ∀ᶠ i in u, g i ≤ f i) : Tiny u H g := by
  intro ε hε
  filter_upwards [h ε hε,h'] with i hi hi' using hi'.trans hi

lemma Tiny.const (hh : Tendsto H u atTop) (c : ℝ) : Tiny u H (fun _ => c) := by
  intro ε hε
  filter_upwards [hh.eventually (eventually_ge_atTop (c/ε))] with i hi
  exact (div_le_iff₀' hε).mp hi

lemma Tiny.add (hf : Tiny u H f) (hg : Tiny u H g) :
    Tiny u H (fun i => f i + g i) := by
  intro ε hε
  filter_upwards [hf (ε/2) (by positivity),hg (ε/2) (by positivity)] with i a b
  linarith

lemma Tiny.mul (hh : Tendsto H u atTop) (hf : Tiny u H f) {c : ℝ} (hc : 0 ≤ c) :
    Tiny u H (fun i => c * f i) := by
  rcases hc.eq_or_lt with rfl | hp
  · simpa only [zero_mul] using Tiny.const hh 0
  intro ε hε
  filter_upwards [hf (ε/c) (by positivity)] with i hi
  rw [div_mul_eq_mul_div] at hi
  exact (le_div_iff₀' hp).mp hi

lemma Tiny.sum {ι : Type} (hh : Tendsto H u atTop) (s : Finset ι)
    (f : ι → ℕ → ℝ) (hf : ∀ j ∈ s, Tiny u H (f j)) :
    Tiny u H (fun i => ∑ j ∈ s, f j i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Tiny.const hh 0
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih (fun j hj => hf j (by simp [hj])))

def tinyRep (u : Ultrafilter ℕ) (H : ℕ → ℝ) (x : U u) :=
  Tiny u H (fun i => height (x.rep i))

lemma tiny_mk {a : ℕ → ℚ} :
    tinyRep u H (liftQ u a) ↔ Tiny u H (fun i => height (a i)) := by
  unfold tinyRep Tiny
  exact forall_congr' fun _ => forall_congr' fun _ =>
    eventually_congr ((eventually_rep_mk u a).mono fun _ h => by simp only [liftQ,h])

def little (hh : Tendsto H u atTop) : Subfield (U u) where
  carrier := {x | tinyRep u H x}
  zero_mem' := by
    rw [← map_zero (liftQ u)]
    exact tiny_mk.mpr (by simpa using Tiny.const hh 0)
  one_mem' := by
    rw [← map_one (liftQ u)]
    exact tiny_mk.mpr (by simpa using Tiny.const hh 0)
  neg_mem' := by
    intro x hx
    rw [← mk_rep x, ← map_neg]
    exact tiny_mk.mpr (by simpa only [Pi.neg_apply,height_neg] using
      (show Tiny u H (fun i => height (x.rep i)) from hx))
  inv_mem' := by
    intro x hx
    rw [← mk_rep x, ← mk_inv]
    exact tiny_mk.mpr (by simpa only [Pi.inv_apply,height_inv] using
      (show Tiny u H (fun i => height (x.rep i)) from hx))
  mul_mem' := by
    intro x y hx hy
    rw [← mk_rep x, ← mk_rep y, ← map_mul]
    exact tiny_mk.mpr (Tiny.mono (Tiny.add hx hy) (.of_forall fun _ => height_mul_le ..))
  add_mem' := by
    intro x y hx hy
    rw [← mk_rep x, ← mk_rep y, ← map_add]
    exact tiny_mk.mpr (Tiny.mono ((Tiny.const hh (Real.log 2)).add (Tiny.add hx hy))
      (.of_forall fun _ => height_add_le ..))

lemma mem_little {hh : Tendsto H u atTop} {x : U u} :
    x ∈ little hh ↔ Tiny u H (fun i => height (x.rep i)) := Iff.rfl

lemma lift_little {hh : Tendsto H u atTop} {a : ℕ → ℚ} :
    liftQ u a ∈ little hh ↔ Tiny u H (fun i => height (a i)) := tiny_mk

lemma little_le (hh : Tendsto H u atTop) : little hh ≤ small hh :=
  fun _ hx => mem_bddHeight.mpr ⟨1,mem_little.mp hx 1 zero_lt_one⟩

#print axioms little_le
#print axioms lift_little
end
end SigmaUltralog

/-! Algebraic elements over the negligible-height field have negligible height. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open Polynomial

lemma little_poly {u : Ultrafilter ℕ} {L : ℕ → ℝ} (hl : Tendsto L u atTop)
    (Q : (ℕ → ℚ)[X]) (hn : Q.map (liftQ u) ≠ 0)
    (hc : ∀ j, liftQ u (Q.coeff j) ∈ little hl)
    (y : ℕ → ℚ) (he : liftQ u (Q.eval y) = 0) : liftQ u y ∈ little hl := by
  let d := Q.natDegree
  let a := fun i => Q.map (Pi.evalRingHom (fun _ => ℚ) i)
  have ne : ∀ᶠ i in u, a i ≠ 0 := by
    obtain ⟨j,hj⟩ : ∃ j, (Q.map (liftQ u)).coeff j ≠ 0 := by
      by_contra! h
      apply hn
      ext j
      rw [h,coeff_zero]
    rw [coeff_map] at hj
    filter_upwards [mk_ne_zero.mp hj] with i hi hz
    have z := congrArg (fun p : ℚ[X] => p.coeff j) hz
    rw [coeff_zero] at z
    exact hi (by simpa only [a,coeff_map,Pi.evalRingHom_apply] using z)
  have hc' (j : Fin (d+2)) (_ : j ∈ Finset.univ) :
      Tiny u L (fun i => height (Q.coeff j.val i)) := lift_little.mp (hc j.val)
  apply lift_little.mpr
  apply Tiny.mono ((Tiny.const hl (Real.log 2)).add
    (Tiny.sum hl Finset.univ (fun (j : Fin (d+2)) i => height (Q.coeff j.val i)) hc'))
  filter_upwards [ne,mk_eq_zero.mp he] with i hi hv
  have root : (a i).IsRoot (y i) := by
    change eval ((Pi.evalRingHom (fun _ => ℚ) i) y) (Q.map _) = 0
    rw [eval_map_apply]
    exact hv
  apply (coeff_height hi root (d:=d) natDegree_map_le).trans
  simp only [a,coeff_map,Pi.evalRingHom_apply,le_refl]

theorem little_closed {u : Ultrafilter ℕ} {L : ℕ → ℝ} (hl : Tendsto L u atTop)
    {K : Type} [Field K] (φ : K →+* U u) (cheap : ∀ a, φ a ∈ little hl)
    {y : U u} (P : K[X]) (hn : P ≠ 0) (he : eval y (P.map φ) = 0) :
    y ∈ little hl := by
  obtain ⟨Q,hq⟩ := Polynomial.map_surjective (liftQ u)
    (fun x => ⟨x.rep,mk_rep _⟩) (P.map φ)
  have m : Q.map (liftQ u) ≠ 0 := hq.symm ▸ (Polynomial.map_ne_zero_iff φ.injective).mpr hn
  have sm (j : ℕ) : liftQ u (Q.coeff j) ∈ little hl := by
    rw [←coeff_map,hq,coeff_map]
    exact cheap _
  have r : liftQ u (Q.eval y.rep)=0 := by
    rw [←eval_map_apply,hq,show liftQ u y.rep=y from mk_rep _]
    exact he
  simpa only [liftQ,mk_rep] using little_poly hl Q m sm y.rep r


theorem outside {u : Ultrafilter ℕ} {L : ℕ → ℝ} (hl : Tendsto L u atTop)
    {K : Type} [Field K] [CharZero K] (φ : K →+* U u)
    {s : Set K} (hs : ∀ x ∈ s, φ x ∈ little hl) {y : K} (hy : φ y ∉ little hl) :
    D ℚ K y ∉ dSpan ℚ s := by
  intro hh
  let E := IntermediateField.adjoin ℚ s
  have hc : E.toSubfield ≤ (little hl).comap φ := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨q,rfl⟩
      exact SubfieldClass.ratCast_mem _ q
    exact fun a ha => hs a ha
  let ψ := φ.comp (algebraMap E K)
  have he : IsAlgebraic E y := IntermediateField.mem_acl.mp (mem_dSpan.mp hh)
  obtain ⟨P,hn,he⟩ := he
  apply hy
  apply little_closed hl ψ (fun a => hc a.property) P hn
  rw [Polynomial.aeval_def,←Polynomial.eval_map] at he
  rw [show P.map ψ = (P.map (algebraMap E K)).map φ from (Polynomial.map_map ..).symm,
    Polynomial.eval_map_apply,he,map_zero]

#print axioms little_closed
#print axioms outside
end
end SigmaUltralog

/-! Total logarithmic price of the rational primes supporting one coordinate. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

def fee (x : ℚ) (v : Place ℚ) : ℝ := penalty v (fun _ : Unit => x)
def cost (x : ℚ) : ℝ := mean (fee x)

lemma fee_nn (x : ℚ) (v : Place ℚ) : 0 ≤ fee x v := penalty_nonneg ..

lemma fee_eq {x : ℚ} {v : Place ℚ} (hx : v.abv x ≠ 1) : fee x v = step v :=
  penalty_of_nonunit (fun h => hx (h ()))

lemma fee_zero {x : ℚ} {v : Place ℚ} (hx : v.abv x = 1) : fee x v = 0 :=
  penalty_of_unit (fun _ => hx)

lemma fee_mean {x : ℚ} (hx : x ≠ 0) : HasMean (fee x) (cost x) :=
  ⟨finiteSupport_penalty (f:=fun _ _ : Unit => x) (fun _ _ => hx) (fun _ => ()),rfl⟩

lemma log_mean (x : ℚ) : HasMean (fun v : Place ℚ => |log (v.abv x)|) (2 * height x) :=
  ⟨(hasMean_log x).light.abs,ArithmeticLimit.abs_log_sum _⟩

lemma cost_pow {x : ℚ} (hx : x ≠ 0) (e : ℕ) : cost (x^e) ≤ 2 * height x := by
  apply (fee_mean (pow_ne_zero e hx)).le (log_mean x)
  intro v
  by_cases h : v.abv x = 1
  · rw [fee_zero (by rw [map_pow,h,one_pow])]
    exact abs_nonneg _
  exact (penalty_le ..).trans ((Transfer.step_ticks v x).le_abs_log (v.abv.pos hx) h)

def Sparse (u : Ultrafilter ℕ) (H : ℕ → ℝ) (x : U u) :=
  Tiny u H (fun i => cost (x.rep i))

lemma sparse_mk {a : ℕ → ℚ} :
    Sparse u H (liftQ u a) ↔ Tiny u H (fun i => cost (a i)) := by
  unfold Sparse Tiny
  exact forall_congr' fun _ => forall_congr' fun _ =>
    eventually_congr ((eventually_rep_mk u a).mono fun _ h => by simp only [liftQ,h])

lemma sparse_pow (hh : Tendsto H u atTop) {a : ℕ → ℚ}
    (hx : liftQ u a ∈ little hh) (hn : ∀ᶠ i in u, a i ≠ 0) (e : ℕ → ℕ) :
    Sparse u H (liftQ u (fun i => a i^e i)) := by
  apply sparse_mk.mpr
  exact ((lift_little.mp hx).mul hh (by norm_num : (0:ℝ) ≤ 2)).mono
    (hn.mono fun i hi => cost_pow hi (e i))

lemma sparse_of_little (hh : Tendsto H u atTop) {x : U u}
    (hx : x ∈ little hh) (hn : x ≠ 0) : Sparse u H x := by
  have he : ∀ᶠ i in u, x.rep i ≠ 0 := mk_ne_zero.mp (by rwa [mk_rep])
  simpa only [pow_one,liftQ,mk_rep] using
    sparse_pow hh (a:=x.rep) (by simpa only [liftQ,mk_rep]) he (fun _ => 1)

lemma fee_le_sum {I : Type} [Fintype I] (x : ℚ) (a f : I → ℚ)
    (h : ∀ j, f j=x ∨ f j=a j) (v : Place ℚ) :
    penalty v f ≤ fee x v + ∑ j, fee (a j) v := by
  have nn := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => fee_nn (a j) v)
  by_cases hn : ∀ j, v.abv (f j) = 1
  · rw [penalty_of_unit hn]
    exact add_nonneg (fee_nn ..) nn
  rw [penalty_of_nonunit hn]
  obtain ⟨j,hj⟩ := not_forall.mp hn
  rcases h j with ha|ha
  · rw [ha] at hj
    exact (fee_eq hj).symm.le.trans (le_add_of_nonneg_right nn)
  rw [ha] at hj
  exact (fee_eq hj).symm.le.trans ((Finset.single_le_sum
    (fun k _ => fee_nn (a k) v) (Finset.mem_univ j)).trans (le_add_of_nonneg_left (fee_nn ..)))

#print axioms sparse_pow
#print axioms sparse_of_little
#print axioms fee_le_sum
end
end SigmaUltralog

/-! Joint logarithmic gain from several charts using a single new coordinate. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {I A K : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

lemma det_coord (b : Basis I K Ω[K⁄ℚ]) (i : I) (w : Ω[K⁄ℚ]) :
    b.det (Function.update b i w) = b.repr w i := by
  have h : b.det.toMultilinearMap.toLinearMap b i = b.coord i := by
    apply b.ext
    intro j
    change b.det (Function.update b i (b j)) = b.coord i (b j)
    by_cases he : i=j
    · subst j
      rw [Function.update_eq_self,Basis.det_self]
      simp [Basis.coord_apply]
    have hz : b.det (Function.update b i (b j)) = 0 :=
      b.det.map_eq_zero_of_eq _ (i:=i) (j:=j) (by simp [Ne.symm he]) he
    rw [hz]
    simp [Basis.coord_apply,Ne.symm he]
  exact DFunLike.congr_fun h w

def points (x : K) (a : I → K) (j : A → I) : Option A → I → K
  | none => a
  | some k => Function.update a (j k) x

def dets (r : A → K) : Option A → K := fun k => k.elim 1 r

lemma jac_points (x : K) (a : I → K) (j : A → I)
    (b : Basis I K Ω[K⁄ℚ]) (hb : ∀ i, dlog ℚ (a i) = b i)
    (r : A → K) (hr : ∀ k, r k=b.repr (dlog ℚ x) (j k)) (k : Option A) :
    dets r k=b.det (fun i => dlog ℚ (points x a j k i)) := by
  cases k with
  | none => simp only [points,hb,Basis.det_self,dets,Option.elim_none]
  | some k =>
    have h : (fun i => dlog ℚ (points x a j (some k) i)) =
        Function.update b (j k) (dlog ℚ x) := by
      funext i
      by_cases hi : i=j k <;> simp [points,hi,hb]
    rw [h,det_coord,←hr]
    rfl

omit [Field K] [CharZero K] [Fintype I] in
lemma point_mem (x : K) (a : I → K) (j : A → I) (k : Option A) (i : I) :
    points x a j k i=x ∨ points x a j k i=a i := by
  cases k with
  | none => exact Or.inr rfl
  | some k => by_cases hi : i=j k <;> simp [points,hi]

def Gain (r : A → ℚ) (m : ℝ) : Prop :=
  ∃ g : Place ℚ → ℝ, HasMean g m ∧
    ∀ v, g v ≤ 0 ∨ ∃ k, g v ≤ log (v.abv (r k))

lemma single_gain (x : ℚ) : Gain (fun _ : Unit => x) (height x) := by
  let l : Place ℚ → ℝ := fun v => log (v.abv x)
  refine ⟨fun v => (2:ℝ)⁻¹ * (|l v|+l v),?_,?_⟩
  · have h := ((log_mean x).add (hasMean_log x)).const_mul (2:ℝ)⁻¹
    rw [add_zero,inv_mul_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0)] at h
    exact h
  intro v
  rcases le_total (l v) 0 with hn|hn
  · left
    simp only [abs_of_nonpos hn,neg_add_cancel,mul_zero,le_refl]
  right
  refine ⟨(),?_⟩
  change (2:ℝ)⁻¹ * (|l v|+l v) ≤ l v
  rw [abs_of_nonneg hn]
  exact le_of_eq (by ring)

omit [DecidableEq I] in
lemma bound_gain [Fintype A] [Nonempty A] (x : ℚ) (a : I → ℚ) (f : A → I → ℚ)
    (r : A → ℚ) (hx : x ≠ 0) (ha : ∀ i, a i ≠ 0) (hf : ∀ k i, f k i=x ∨ f k i=a i)
    {g : Place ℚ → ℝ} {m : ℝ} (hg : HasMean g m)
    (pick : ∀ v : Place ℚ, ∃ k, g v ≤ log (v.abv (r k)))
    {L : ℝ} (h : ∀ sel : Place ℚ → A, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (r (sel v))) - penalty v (f (sel v))) ≤ L) :
    m - cost x ≤ L + ∑ i, cost (a i) := by
  choose sel hs using pick
  have hn (k i) : f k i ≠ 0 := (hf k i).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ ha i)
  have hm : HasMean (fun v : Place ℚ => log (v.abv (r (sel v))) - penalty v (f (sel v)))
      (∑ᶠ v : Place ℚ, v.weight * (log (v.abv (r (sel v))) - penalty v (f (sel v)))) :=
    ⟨(finiteSupport_log r sel).sub (finiteSupport_penalty hn sel),rfl⟩
  have hm' := hasMean_sum (s:=Finset.univ) (f:=fun i => fee (a i))
    (m:=fun i => cost (a i)) (fun i _ => fee_mean (ha i))
  refine le_trans ((hg.sub (fee_mean hx)).le (hm.add hm') ?_) (by gcongr; exact h sel)
  intro v
  have aux := fee_le_sum x a (f (sel v)) (hf (sel v)) v
  linarith [hs v]

#print axioms det_coord
#print axioms jac_points
#print axioms single_gain
#print axioms bound_gain
end
end SigmaUltralog

/-! A common upper bound on gains at all places. Coordinates of a logarithmic differential with negligible radical are negligible. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {I A K : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

structure Model (H : ℕ → ℝ) (φ : K →+* U u) : Prop where
  lim : Tendsto H u atTop
  ht : ∀ z, φ z ∈ small lim

structure LogBasis (H : ℕ → ℝ) (φ : K →+* U u) (b : Basis I K Ω[K⁄ℚ]) : Prop where
  data : ∃ a : I → K, (∀ i, a i ≠ 0) ∧ (∀ i, Sparse u H (φ (a i))) ∧ ∀ i, dlog ℚ (a i)=b i

variable [Algebra.EssFiniteType ℚ K] {φ : K →+* U u} {b : Basis I K Ω[K⁄ℚ]}

theorem LogBasis.gain [Fintype A] (M : Model H φ) (B : LogBasis H φ b)
    {x : K} (hx : x ≠ 0) (j : A → I) (r : A → K)
    (hr : ∀ k, r k=b.repr (dlog ℚ x) (j k)) (hrn : ∀ k, r k ≠ 0)
    {m : ℕ → ℝ} (hg : ∀ᶠ i in u, Gain (fun k => (φ (r k)).rep i) (m i)) :
    Tiny u H (fun i => m i - cost ((φ x).rep i)) := by
  obtain ⟨a,ha,sa,hb⟩ := B.data
  let f := points x a j
  have hf (k l) : f k l ≠ 0 := by
    unfold f
    rcases point_mem x a j k l with h|h
    · exact h.symm ▸ hx
    exact h.symm ▸ ha l
  have hn : ∀ k, dets r k ≠ 0 := by
    rintro (_|k)
    · exact one_ne_zero
    exact hrn k
  have ht := fun z => mem_bddHeight.mp (M.ht z)
  have hd : ∃ l : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ l := ⟨_,fun _ => le_rfl⟩
  have nz (w : K) (h : w ≠ 0) : ∀ᶠ i in u, (φ w).rep i ≠ 0 :=
    mk_ne_zero.mp (by rw [mk_rep]; exact (map_ne_zero φ).mpr h)
  have an : ∀ᶠ i in u, ∀ l, (φ (a l)).rep i ≠ 0 :=
    eventually_all.mpr fun l => nz _ (ha l)
  have o : ∀ᶠ i in u, (φ (dets r none)).rep i=1 := (eval_quot φ).one
  have ts := Tiny.sum M.lim Finset.univ (fun l i => cost ((φ (a l)).rep i)) (fun l _ => sa l)
  intro ε hε
  have hε' : 0 < ε/2 := by positivity
  have w := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd M.lim (cheap_Q M.lim) ht b f hf (dets r)
    (jac_points x a j b hb r hr) hn hε'
  filter_upwards [an,nz x hx,o,hg,w,((Tiny.const M.lim (charge ℚ ℚ)).add ts) _ hε']
    with i hi xi oi mi wi si
  obtain ⟨g,hg,hp⟩ := mi
  have pp (k l) : (φ (f k l)).rep i=(φ x).rep i ∨ (φ (f k l)).rep i=(φ (a l)).rep i := by
    unfold f
    rcases point_mem x a j k l with h|h
    · exact Or.inl (by rw [h])
    exact Or.inr (by rw [h])
  have pick (v : Place ℚ) : ∃ k, g v ≤ log (v.abv ((φ (dets r k)).rep i)) := by
    rcases hp v with h|⟨k,h⟩
    · exact ⟨none,by rw [oi,map_one,Real.log_one]; exact h⟩
    exact ⟨some k,h⟩
  have z := bound_gain _ _ _ _ xi hi pp hg pick wi
  linarith

theorem LogBasis.coeff (M : Model H φ) (B : LogBasis H φ b)
    {x : K} (hx : x ≠ 0) (hs : Sparse u H (φ x)) (i : I) :
    φ (b.repr (dlog ℚ x) i) ∈ little M.lim := by
  by_cases h : b.repr (dlog ℚ x) i=0
  · rw [h,map_zero]; exact zero_mem _
  have g := B.gain M hx (fun _ : Unit => i) (fun _ => b.repr (dlog ℚ x) i)
    (fun _ => rfl) (fun _ => h) (m:=fun n => height ((φ (b.repr (dlog ℚ x) i)).rep n))
    (.of_forall fun _ => single_gain _)
  exact mem_little.mpr ((g.add hs).mono (.of_forall fun _ => (sub_add_cancel ..).ge))

#print axioms LogBasis.gain
#print axioms LogBasis.coeff
end
end SigmaUltralog

/-! Extend a logarithmic basis of negligible parameters by sparse coordinates. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical

variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u}

def Model.L (M : Model H φ) : IntermediateField ℚ K :=
  ((little M.lim).comap φ).toIntermediateField (fun q => by
    exact SubfieldClass.ratCast_mem _ q)

lemma Model.mem_L (M : Model H φ) {x : K} : x ∈ M.L ↔ φ x ∈ little M.lim := Iff.rfl

lemma Model.mem_iff (M : Model H φ) (x : K) :
    x ∈ M.L ↔ dlog ℚ x ∈ dSpan ℚ (M.L : Set K) := by
  constructor
  · intro h
    rw [←span_dlog_eq]
    exact Submodule.subset_span (Set.mem_image_of_mem _ h)
  intro h
  by_contra hn
  apply outside M.lim φ (s:=(M.L : Set K)) (fun _ ht => ht) (y:=x) hn
  have nx : x ≠ 0 := by rintro rfl; exact hn (zero_mem _)
  simpa only [dlog,smul_smul,mul_inv_cancel₀ nx,one_smul] using
    (dSpan ℚ (M.L : Set K)).smul_mem x h

variable {I : Type}

def Active (E : IntermediateField ℚ K) (b : Basis I K Ω[K⁄ℚ]) (i : I) : Prop :=
  b i ∉ dSpan ℚ (E : Set K)

structure Adapted (E : IntermediateField ℚ K) (b : Basis I K Ω[K⁄ℚ]) : Prop where
  zero : ∀ i, Active E b i → ∀ x ∈ E, b.repr (D ℚ K x) i=0

lemma in_span {E : IntermediateField ℚ K} {b : Basis I K Ω[K⁄ℚ]} {w : Ω[K⁄ℚ]}
    (h : ∀ i, Active E b i → b.repr w i=0) :
    w ∈ dSpan ℚ (E : Set K) := by
  let S := dSpan ℚ (E : Set K)
  have he : w ∈ Submodule.span K (b '' {i | b i ∈ S}) := by
    rw [b.mem_span_image]
    exact fun i hi => by
      by_contra hh
      exact (Finsupp.mem_support_iff.mp hi) (h i hh)
  exact (Submodule.span_le.mpr (Set.image_subset_iff.mpr (fun _ hi => hi)) :
    Submodule.span K (b '' {i | b i ∈ S}) ≤ S) he

lemma adapted_of (E : IntermediateField ℚ K) (r t : Set K)
    (ht : t ⊆ E) (htr : t ⊆ r)
    (st : dlog ℚ '' (E : Set K) ⊆ Submodule.span K (dlog ℚ '' t))
    (b : Basis r K Ω[K⁄ℚ]) (hb : ∀ i, dlog ℚ i.val=b i) : Adapted E b := by
  constructor
  intro i hi x hx
  have le : dSpan ℚ (E : Set K) ≤ LinearMap.ker (b.coord i) := by
    rw [←span_dlog_eq]
    refine le_trans (Submodule.span_le.mpr st) (Submodule.span_le.mpr ?_)
    rintro _ ⟨y,hy,rfl⟩
    let j : r := ⟨y,htr hy⟩
    have ne : j ≠ i := by
      rintro rfl
      apply hi
      rw [←hb,←span_dlog_eq]
      exact Submodule.subset_span (Set.mem_image_of_mem _ (ht hy))
    change b.coord i (dlog ℚ j.val)=0
    rw [hb]
    simp [Basis.coord_apply,ne]
  have mm : D ℚ K x ∈ dSpan ℚ (E : Set K) := Submodule.subset_span (Set.mem_image_of_mem _ hx)
  exact (LinearMap.mem_ker.mp (le mm))

lemma log_of (M : Model H φ) (r s : Set K)
    (hs : ∀ x ∈ s, x ≠ 0 → Sparse u H (φ x)) (hr : r ⊆ (M.L : Set K) ∪ s)
    (b : Basis r K Ω[K⁄ℚ]) (hb : ∀ i, dlog ℚ i.val=b i) : LogBasis H φ b := by
  have hn (i : r) : i.val ≠ 0 := by
    intro h
    apply b.ne_zero i
    rw [←hb,h,dlog,inv_zero,zero_smul]
  refine ⟨⟨Subtype.val,hn,?_,hb⟩⟩
  · intro i
    rcases hr i.property with h|h
    · exact sparse_of_little M.lim (M.mem_L.mp h) ((map_ne_zero φ).mpr (hn i))
    exact hs _ h (hn i)

variable [Algebra.EssFiniteType ℚ K]

set_option maxHeartbeats 400000 in
theorem adapted (M : Model H φ) (s : Set K)
    (hs : ∀ x ∈ s, x ≠ 0 → Sparse u H (φ x)) (gen : dSpan ℚ ((M.L : Set K) ∪ s) = ⊤) :
    ∃ (J : Type) (_ : Fintype J) (b : Basis J K Ω[K⁄ℚ]), LogBasis H φ b ∧ Adapted M.L b := by
  let E : Set K := M.L
  obtain ⟨t,ht,_,st,lt⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K (dlog ℚ : K → Ω[K⁄ℚ])) (Set.empty_subset E)
  obtain ⟨r,hr,htr,sr,lr⟩ := exists_linearIndepOn_extension lt
    (ht.trans (Set.subset_union_left (t:=s)))
  let v : r → Ω[K⁄ℚ] := fun i => dlog ℚ i.val
  have sp : ⊤ ≤ Submodule.span K (Set.range v) := by
    rw [←gen,←span_dlog_eq,Submodule.span_le]
    rw [Set.image_eq_range (dlog ℚ) r] at sr
    exact sr
  let b := Basis.mk (show LinearIndependent K v from lr) sp
  let _ : Finite r := b.linearIndependent.finite
  have hb (i : r) : dlog ℚ i.val=b i := (Basis.mk_apply (show LinearIndependent K v from lr) sp i).symm
  exact ⟨r,Fintype.ofFinite r,b,log_of M r s hs hr b hb,adapted_of M.L r t ht htr st b hb⟩

#print axioms Model.mem_iff
#print axioms adapted
#print axioms in_span
end
end SigmaUltralog

/-! Weight elimination for a family of derivations killing the coefficient field. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical

variable {I A K : Type} [Field K] [CharZero K] {b : Basis I K Ω[K⁄ℚ]}
    {L : IntermediateField ℚ K} {z : A → K}

lemma eigen (i : I) (h : ∀ x ∈ L, b.repr (D ℚ K x) i=0)
    {x y : K} (hx : x ∈ L) (hy : y ≠ 0) :
    b.coord i (D ℚ K (x*y)) = b.repr (dlog ℚ y) i * (x*y) := by
  rw [Derivation.leibniz,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    Basis.coord_apply,Basis.coord_apply,h x hx,dlog,map_smul,Finsupp.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma annihilate {s : Finset A} {c : A → K} (hc : ∀ a, c a ∈ L) (hn : ∀ a, z a ≠ 0)
    (i : I) (hi : ∀ x ∈ L, b.repr (D ℚ K x) i=0) (t : K)
    (h : ∑ a ∈ s, c a * z a=0) :
    ∑ a ∈ s, (b.repr (dlog ℚ (z a)) i - t) * c a * z a=0 := by
  calc
    _ = b.coord i (D ℚ K (∑ a ∈ s, c a * z a)) - t * (∑ a ∈ s, c a * z a) := by
      rw [map_sum,map_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [eigen i hi (hc a) (hn a)]
      ring
    _ = 0 := by rw [h,map_zero,map_zero,mul_zero,sub_zero]

theorem diagonal (hn : ∀ a, z a ≠ 0)
    (hw : ∀ a i, b.repr (dlog ℚ (z a)) i ∈ L)
    (hd : ∀ a j, a ≠ j → ∃ i, (∀ x ∈ L, b.repr (D ℚ K x) i=0) ∧
      b.repr (dlog ℚ (z a)) i ≠ b.repr (dlog ℚ (z j)) i)
    (s : Finset A) (c : A → K) (hc : ∀ a, c a ∈ L) (h : ∑ a ∈ s, c a * z a=0) :
    ∀ a ∈ s, c a=0 := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j s hj ih =>
    have rest (a : A) (ha : a ∈ s) : c a=0 := by
      obtain ⟨i,hi,ne⟩ := hd a j (by rintro rfl; exact hj ha)
      let f (k : A) := (b.repr (dlog ℚ (z k)) i - b.repr (dlog ℚ (z j)) i) * c k
      have hf : ∀ k, f k ∈ L := fun k => mul_mem (sub_mem (hw k i) (hw j i)) (hc k)
      have he : ∑ k ∈ s, f k * z k=0 := by
        have t := annihilate hc hn i hi (b.repr (dlog ℚ (z j)) i) h
        rwa [Finset.sum_insert hj,sub_self,zero_mul,zero_mul,zero_add] at t
      exact (mul_eq_zero.mp (ih f hf he a ha)).resolve_left (sub_ne_zero.mpr ne)
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|hh
    · rw [Finset.sum_insert hj,Finset.sum_eq_zero (fun k hk => by rw [rest k hk,zero_mul]),
        add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (hn a)
    exact rest a hh

#print axioms diagonal
end
end SigmaUltralog

/-! Multiplicative independence modulo negligible height implies algebraic independence for sparse elements. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical

variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u}

variable {A I : Type} {b : Basis I K Ω[K⁄ℚ]} {z : A → K} {E : IntermediateField ℚ K}

lemma separated (M : Model H φ) (B : Adapted M.L b) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : x/y ∉ M.L) : ∃ i, (∀ w ∈ M.L, b.repr (D ℚ K w) i=0) ∧
      b.repr (dlog ℚ x) i ≠ b.repr (dlog ℚ y) i := by
  by_contra! hh
  apply hd
  rw [M.mem_iff,dlog_div ℚ hx hy]
  apply in_span (b:=b)
  intro i hi
  rw [map_sub,Finsupp.sub_apply,hh i (B.zero i hi),sub_self]

def mon (z : A → K) (m : A →₀ ℕ) : K := m.prod fun j n => z j ^ n

omit [CharZero K] in
lemma mon_ne (hn : ∀ j, z j ≠ 0) (m : A →₀ ℕ) : mon z m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hn j)

lemma mon_coeff (hn : ∀ j, z j ≠ 0) (hw : ∀ j i, b.repr (dlog ℚ (z j)) i ∈ E)
    (m : A →₀ ℕ) (i : I) : b.repr (dlog ℚ (mon z m)) i ∈ E := by
  have hp (j : A) (n : ℕ) : b.repr (dlog ℚ (z j ^ n)) i ∈ E := by
    induction n with
    | zero => simp [dlog]
    | succ n ih =>
      rw [pow_succ,dlog_mul ℚ (pow_ne_zero _ (hn j)) (hn j),map_add,Finsupp.add_apply]
      exact add_mem ih (hw j i)
  change b.repr (dlog ℚ (∏ j ∈ m.support, z j ^ m j)) i ∈ E
  generalize m.support = s
  induction s using Finset.induction_on with
  | empty => simp [dlog]
  | @insert j s hj ih =>
    have h : ∏ k ∈ s, z k ^ m k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hn k)
    rw [Finset.prod_insert hj,dlog_mul ℚ (pow_ne_zero _ (hn j)) h,map_add,Finsupp.add_apply]
    exact add_mem (hp ..) ih

variable [Algebra.EssFiniteType ℚ K]

theorem independence (M : Model H φ)
    (hn : ∀ j, z j ≠ 0) (hs : ∀ j, Sparse u H (φ (z j)))
    (gen : dSpan ℚ ((M.L : Set K) ∪ Set.range z) = ⊤)
    (sep : ∀ m n, m ≠ n → mon z m / mon z n ∉ M.L) :
    AlgebraicIndependent M.L z := by
  have sp : ∀ x ∈ Set.range z, x ≠ 0 → Sparse u H (φ x) := by
    rintro _ ⟨j,rfl⟩ _
    exact hs j
  obtain ⟨J,f,b',hb,ad⟩ := adapted M _ sp gen
  have h (j : A) (i : J) : b'.repr (dlog ℚ (z j)) i ∈ M.L :=
    M.mem_L.mpr (hb.coeff M (hn j) (hs j) i)
  rw [IntermediateField.ai_iff_li_monomials,linearIndependent_iff']
  intro s c hc a ha
  simp only [Algebra.smul_def] at hc
  have hh := diagonal (mon_ne hn) (mon_coeff hn h)
    (fun m n he => separated M ad (mon_ne hn m) (mon_ne hn n) (sep m n he))
    s (fun t => (c t : K)) (fun t => (c t).property) hc a ha
  exact Subtype.ext hh

#print axioms mon_coeff
#print axioms independence
end
end SigmaUltralog

/-! Heights of quotients of different monomials in pairwise coprime integers. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical

lemma log_nat {z : ℕ} (hz : z ≠ 0) : height (z:ℚ)=Real.log z := by
  have h : (1:ℝ) ≤ z := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
  rw [←Int.cast_natCast,height_intCast,Int.norm_eq_abs,Int.cast_natCast,abs_of_nonneg
    (Nat.cast_nonneg z),max_eq_right h]

lemma log_num (x : ℚ) {z : ℕ} (hz : z ≠ 0) (hx : x ≠ 0) (h : z ∣ x.num.natAbs) :
    height (z:ℚ) ≤ height x := by
  rw [log_nat hz,height_eq,Height.logHeight₁_eq_log_mulHeight₁,Rat.mulHeight₁_eq_max,
    Module.finrank_self,Nat.cast_one,div_one]
  apply Real.log_le_log (by positivity)
  exact_mod_cast (Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx)) h).trans
    (le_max_left _ x.den)

lemma num_dvd {a t z : ℕ} {x : ℚ} (h : x * t = (z:ℚ) * a) (hc : z.Coprime t) :
    z ∣ x.num.natAbs := by
  have hq : (x.num:ℚ) * t = (z:ℚ) * (x.den * (a:ℚ)) := by
    rw [←Rat.den_mul_eq_num,mul_assoc,h]
    ring
  have hi : x.num * (t:ℤ) = (z:ℤ) * ((x.den:ℤ) * a) := by exact_mod_cast hq
  apply hc.dvd_of_dvd_mul_right
  simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr
    (show (z:ℤ) ∣ x.num * (t:ℤ) from ⟨_,hi⟩)

variable {A : Type} [Fintype A]

lemma mon_eq (a : A → ℕ) (m : A →₀ ℕ) :
    mon (fun j => (a j:ℚ)) m = ∏ j, (a j : ℚ) ^ (m j) :=
  Finsupp.prod_fintype m _ (by simp)

lemma mon_num {a : A → ℕ} (h : ∀ j, a j ≠ 0) (hc : Pairwise fun j k => (a j).Coprime (a k))
    (m n : A →₀ ℕ) (j : A) (hj : n j < m j) :
    height (a j : ℚ) ≤ height (mon (fun k => (a k:ℚ)) m / mon (fun k => (a k:ℚ)) n) := by
  have ha (k) : (a k:ℚ) ≠ 0 := by exact_mod_cast h k
  apply log_num _ (h j) (div_ne_zero (mon_ne ha m) (mon_ne ha n))
  let t (l : A →₀ ℕ) := ∏ k ∈ Finset.univ.erase j, a k ^ l k
  have he (l : A →₀ ℕ) :
      mon (fun k => (a k:ℚ)) l = (a j:ℚ)^(l j) * t l := by
    rw [mon_eq,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [t,Nat.cast_prod,Nat.cast_pow]
  have ct : (a j).Coprime (t n) := Nat.Coprime.prod_right fun k hk =>
    (hc (Finset.ne_of_mem_erase hk).symm).pow_right _
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show n j+1 ≤ m j from hj)
  apply num_dvd (a:=a j^d * t m) _ ct
  have nt : (t n:ℚ) ≠ 0 := by
    exact_mod_cast (show t n ≠ 0 from Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (h k))
  rw [he,he,hd,pow_add,pow_succ,Nat.cast_mul,Nat.cast_pow]
  have hj' := ha j
  field_simp

#print axioms mon_num
end
end SigmaUltralog

/-! Pairwise coprime integers of nonnegligible height are multiplicatively independent modulo the negligible subfield. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical

variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u}

variable {A : Type} [Fintype A] {z : A → K} {a : ℕ → A → ℕ}

omit [CharZero K] in
lemma eval_mon (he : ∀ j, φ (z j)=liftQ u (fun i => (a i j:ℚ))) (m : A →₀ ℕ) :
    φ (mon z m) = liftQ u (fun i => mon (fun j => (a i j:ℚ)) m) := by
  let g (j : A) := fun i => (a i j:ℚ)
  have eq : (fun i => mon (fun j => (a i j:ℚ)) m) = ∏ j, g j ^ m j := by
    funext i
    simp only [mon_eq,Finset.prod_apply,Pi.pow_apply,g]
  rw [eq,mon,Finsupp.prod_fintype _ _ (by simp),map_prod,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_pow,map_pow,he]

lemma quotient_bound (M : Model H φ) (he : ∀ j, φ (z j)=liftQ u (fun i => (a i j:ℚ)))
    (hn : ∀ i j, a i j ≠ 0) (hc : ∀ i, Pairwise fun j k => (a i j).Coprime (a i k))
    (m n : A →₀ ℕ) (j : A) (hj : n j < m j) (h : mon z m / mon z n ∈ M.L) :
    z j ∈ M.L := by
  have e (l : A →₀ ℕ) : ∀ᶠ i in u, (φ (mon z l)).rep i =
      mon (fun k => (a i k:ℚ)) l := by
    rw [eval_mon he]
    exact eventually_rep_mk ..
  have q : ∀ᶠ i in u, (φ (mon z m / mon z n)).rep i =
      (φ (mon z m)).rep i / (φ (mon z n)).rep i := by
    apply mk_eq_mk.mp
    change Ultrafield.mk _ = Ultrafield.mk ((φ (mon z m)).rep / (φ (mon z n)).rep)
    rw [mk_rep,mk_div,mk_rep,mk_rep,map_div₀]
  rw [M.mem_L,he,lift_little]
  apply (mem_little.mp (M.mem_L.mp h)).mono
  filter_upwards [q,e m,e n] with i qi mi ni
  rw [qi,mi,ni]
  exact mon_num (hn i) (hc i) m n j hj

lemma coprime_sep (M : Model H φ) (he : ∀ j, φ (z j)=liftQ u (fun i => (a i j:ℚ)))
    (hn : ∀ i j, a i j ≠ 0) (hc : ∀ i, Pairwise fun j k => (a i j).Coprime (a i k))
    (large : ∀ j, z j ∉ M.L) : ∀ m n, m ≠ n → mon z m / mon z n ∉ M.L := by
  intro m n h hq
  apply h
  ext j
  refine le_antisymm (le_of_not_gt fun hj => large j (quotient_bound M he hn hc m n j hj hq)) ?_
  exact le_of_not_gt fun hj =>
    large j (quotient_bound M he hn hc n m j hj (by simpa only [inv_div] using inv_mem hq))

#print axioms coprime_sep
end
end SigmaUltralog

/-! A logarithmic basis containing every independent coordinate and a basis for the parameters. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical

variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u}

variable {A I : Type} {z : A → K} {b : Basis (A ⊕ I) K Ω[K⁄ℚ]}

structure Coordinates (E : IntermediateField ℚ K) (z : A → K)
    (b : Basis (A ⊕ I) K Ω[K⁄ℚ]) : Prop where
  main : ∀ j, dlog ℚ (z j)=b (.inl j)
  smallSpan : Submodule.span K (Set.range (b ∘ Sum.inr)) = dSpan ℚ (E : Set K)

theorem Coordinates.param {E : IntermediateField ℚ K} (B : Coordinates E z b)
    {x : K} (hx : x ∈ E) (j : A) : b.coord (.inl j) (dlog ℚ x)=0 := by
  have h : dSpan ℚ (E : Set K) ≤ LinearMap.ker (b.coord (.inl j)) := by
    rw [←B.smallSpan,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    simp [LinearMap.mem_ker,Basis.coord_apply]
  apply LinearMap.mem_ker.mp
  apply h
  rw [←span_dlog_eq]
  exact Submodule.subset_span (Set.mem_image_of_mem _ hx)

variable [Algebra.EssFiniteType ℚ K]

theorem coordinates (M : Model H φ)
    (hn : ∀ j, z j ≠ 0) (hs : ∀ j, Sparse u H (φ (z j)))
    (gen : dSpan ℚ ((M.L : Set K) ∪ Set.range z) = ⊤)
    (sep : ∀ m n, m ≠ n → mon z m / mon z n ∉ M.L) :
    ∃ (J : Type) (_ : Fintype J) (b : Basis (A ⊕ J) K Ω[K⁄ℚ]),
      LogBasis H φ b ∧ Coordinates M.L z b := by
  obtain ⟨ai,dis⟩ := ai_field_iff.mp (independence M hn hs gen sep)
  let v := dlog ℚ ∘ z
  have li : LinearIndependent K v := li_dlog_iff.mpr ai
  have sp : Submodule.span K (Set.range v) = dSpan ℚ (Set.range z) := by
    rw [show v=dlog ℚ ∘ z from rfl,Set.range_comp,span_dlog_eq]
  obtain ⟨J,m,_,hh,ll⟩ := exists_linearIndependent' K
    (fun x : M.L => dlog ℚ (x:K))
  let w (i : J) := dlog ℚ (m i:K)
  have sw : Submodule.span K (Set.range w)=dSpan ℚ (M.L : Set K) := by
    rw [←span_dlog_eq,Set.image_eq_range]
    exact hh
  have ld : Disjoint (Submodule.span K (Set.range v)) (Submodule.span K (Set.range w)) :=
    by rwa [sp,sw]
  have lind : LinearIndependent K (Sum.elim v w) := li.sum_type ll ld
  have full : ⊤ ≤ Submodule.span K (Set.range (Sum.elim v w)) := by
    rw [Set.Sum.elim_range,Submodule.span_union,sp,sw,sup_comm,←dSpan_union,gen]
  let b' := Basis.mk lind full
  let _ : Finite J := ll.finite
  have hl (j : A) : dlog ℚ (z j)=b' (.inl j) := (Basis.mk_apply lind full (.inl j)).symm
  have hr (i : J) : dlog ℚ (m i:K)=b' (.inr i) := (Basis.mk_apply lind full (.inr i)).symm
  have he : b' ∘ Sum.inr = w := funext fun i => (hr i).symm
  have h0 (i : J) : (m i:K) ≠ 0 := by
    intro h
    apply b'.ne_zero (.inr i)
    rw [←hr,h,dlog,inv_zero,zero_smul]
  refine ⟨J,Fintype.ofFinite J,b',⟨Sum.elim z (fun i => (m i:K)),?_,?_,?_⟩,
    hl,by rw [he,sw]⟩
  · rintro (j|i)
    · exact hn j
    exact h0 i
  · rintro (j|i)
    · exact hs j
    exact sparse_of_little M.lim (M.mem_L.mp (m i).property) ((map_ne_zero φ).mpr (h0 i))
  rintro (j|i)
  · exact hl j
  exact hr i

#print axioms Coordinates.param
#print axioms coordinates
end
end SigmaUltralog

/-! Logarithmic derivative of a product of shifts minus one, with a moving prefactor. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical

variable {K A I : Type} [Field K] [CharZero K]
variable {E : IntermediateField ℚ K} {z : A → K} {b : Basis (A ⊕ I) K Ω[K⁄ℚ]}

lemma log_prod (f : A → K) (h : ∀ j, f j ≠ 0) (s : Finset A) :
    dlog ℚ (∏ j ∈ s, f j) = ∑ j ∈ s, dlog ℚ (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [dlog]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj,
      dlog_mul ℚ (h j) (Finset.prod_ne_zero_iff.mpr fun k _ => h k),ih]

lemma Coordinates.shift (B : Coordinates E z b) (j k : A) :
    b.coord (.inl j) (dlog ℚ (z k - 1)) =
      z k / (z k - 1) * b.coord (.inl j) (b (.inl k)) := by
  have h : D ℚ K (z k-1) = z k • b (.inl k) := by
    rw [map_sub,Derivation.map_one_eq_zero,sub_zero,←B.main,self_smul_dlog]
  rw [dlog,h,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

def slope (y t : K) := (y+1) / y * (t / (t-1))

omit [CharZero K] in
lemma slope_ne {y t : K} (hy : y ≠ 0) (hp : y+1 ≠ 0) (ht : t ≠ 0) (hm : t-1 ≠ 0) :
    slope y t ≠ 0 := mul_ne_zero (div_ne_zero hp hy) (div_ne_zero ht hm)

theorem Coordinates.slope [Fintype A] (B : Coordinates E z b)
    {y c : K} (hc : c ∈ E) (hn : c ≠ 0) (hm : ∀ k, z k - 1 ≠ 0)
    (he : y+1=c*∏ k, (z k-1)) (j : A) :
    SigmaUltralog.slope y (z j)=b.repr (dlog ℚ y) (.inl j) := by
  have id : b.coord (.inl j) (dlog ℚ (y+1)) = z j / (z j-1) := by
    rw [he,dlog_mul ℚ hn (Finset.prod_ne_zero_iff.mpr fun k _ => hm k),
      log_prod _ hm,map_add,B.param hc,zero_add,map_sum,Finset.sum_eq_single j]
    · rw [B.shift]
      simp [Basis.coord_apply]
    · intro k _ hk
      rw [B.shift]
      simp [Basis.coord_apply,hk]
    · simp
  have h : D ℚ K y = (y+1) • dlog ℚ (y+1) := by
    rw [self_smul_dlog,map_add,Derivation.map_one_eq_zero,add_zero]
  rw [←Basis.coord_apply,dlog,h,map_smul,map_smul,smul_eq_mul,smul_eq_mul,id,
    SigmaUltralog.slope]
  ring

#print axioms Coordinates.slope
end
end SigmaUltralog

/-! At each finite place choose an active coordinate that preserves the denominator. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

structure Link {A : Type} [Fintype A] (a d y : ℕ) (z : A → ℕ) : Prop where
  hp : 0 < a
  dp : 0 < d
  yp : 0 < y
  zp : ∀ j, 1 < z j
  cop : Pairwise fun j k => (z j).Coprime (z k)
  eq : d*(y+1)=a*∏ j, (z j-1)

lemma ord_one (v : FinPlace ℚ) : ord v 1=0 := by simp [ord]

lemma slope_local (v : FinPlace ℚ) {y z : ℤ}
    (hy : y ≠ 0) (hyp : y+1 ≠ 0) (hz : z ≠ 0) (hzm : z-1 ≠ 0) (hyv : 0 < ord v y) :
    ord v y - ord v z ≤ log (v.abv (slope (y:ℚ) (z:ℚ))) := by
  have he := ord.linear v (a:=y+1) (b:=y) 1 (-1) (z:=1) one_ne_zero (by ring)
  rw [ord_one] at he
  have hm := (min_le_iff.mp he).resolve_right hyv.not_ge
  rw [slope,←Int.cast_one (R:=ℚ),←Int.cast_add,←Int.cast_sub,map_mul,map_div₀,map_div₀,
    Real.log_mul (div_ne_zero (ord.pos v hyp).ne' (ord.pos v hy).ne')
      (div_ne_zero (ord.pos v hz).ne' (ord.pos v hzm).ne'),
    Real.log_div (ord.pos v hyp).ne' (ord.pos v hy).ne',
    Real.log_div (ord.pos v hz).ne' (ord.pos v hzm).ne']
  have hn := ord.nonneg v (z-1)
  unfold ord at *
  linarith

variable {A : Type} [Fintype A] {a d y : ℕ} {z : A → ℕ}

lemma Link.pick [Nonempty A] (h : Link a d y z) (v : FinPlace ℚ)
    (hv : ord v (a+d) < ord v y) : ∃ j, ord v (z j) ≤ ord v (a+d) := by
  let i : A := Classical.arbitrary A
  by_cases hh : ∃ j, j ≠ i
  · obtain ⟨j,hj⟩ := hh
    obtain ⟨r,s,e⟩ := (h.cop hj).isCoprime
    have h0 := ord.linear v r s one_ne_zero e.symm
    rw [ord_one] at h0
    rcases min_le_iff.mp (h0.trans (ord.nonneg v (a+d))) with t|t
    · exact ⟨j,t⟩
    exact ⟨i,t⟩
  have eq := h.eq
  rw [Fintype.prod_eq_single i (fun j hj => (hh ⟨j,hj⟩).elim)] at eq
  have e : (d:ℤ)*(y+1)=a*((z i:ℤ)-1) := by
    have ec := congrArg (fun n : ℕ => (n:ℤ)) eq
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (h.zp i).le] using ec
  have hp := h.hp
  have nz : (a:ℤ)+d ≠ 0 := by positivity
  have h1 := ord.linear v (a:=z i) (b:=y) a (-(d:ℤ)) nz (by linarith)
  exact ⟨i,(min_le_iff.mp h1).resolve_right hv.not_ge⟩

theorem Link.gain [Nonempty A] (h : Link a d y z) :
    Gain (fun j => slope (y:ℚ) (z j:ℚ)) (log (y:ℝ)-log ((a:ℝ)+d)) := by
  let L := log (y:ℝ)-log ((a:ℝ)+d)
  have t := ((hasMean_arch (P:=Place ℚ) L).add (hasMean_log (((a:ℤ)+d:ℤ):ℚ))).sub
    (hasMean_log (((y:ℕ):ℤ):ℚ))
  rw [add_zero,sub_zero] at t
  refine ⟨_,t,?_⟩
  intro v
  cases v with
  | inf v =>
    left
    change arch (Place.inf v) L + log ((Place.inf v).abv (((a:ℤ)+d:ℤ):ℚ)) -
      log ((Place.inf v).abv ((y:ℤ):ℚ)) ≤ 0
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),inf_log,inf_log,
      Int.cast_add,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast]
    unfold L
    linarith
  | fin v =>
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro he; cases he)),zero_add]
    change log (v.abv _) - log (v.abv _) ≤ 0 ∨ ∃ j, _ ≤ log (v.abv _)
    by_cases hv : ord v (a+d) < ord v y
    · right
      obtain ⟨j,hj⟩ := h.pick v hv
      refine ⟨j,?_⟩
      have hp := h.yp
      have hz := h.zp j
      have g := slope_local v (y:=y) (z:=z j) (by omega) (by omega) (by omega)
        (by omega) ((ord.nonneg ..).trans_lt hv)
      rw [Int.cast_natCast,Int.cast_natCast] at g
      change log (v.abv (((a:ℤ)+d:ℤ):ℚ)) - log (v.abv ((y:ℤ):ℚ)) ≤
        log (v.abv (slope (y:ℚ) (z j:ℚ)))
      unfold ord at *
      linarith
    left
    unfold ord at hv
    linarith

#print axioms Link.pick
#print axioms Link.gain
end
end SigmaUltralog

/-! For a positive rational integer the support price is at most the log of the radical. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open UniqueFactorizationMonoid (radical)

def rad (y : ℕ) : ℕ := radical y

lemma unit_dvd (v : FinPlace ℚ) {x y : ℕ} (h : x ∣ y) (hy : v.abv (y:ℚ) = 1) :
    v.abv (x:ℚ)=1 := by
  have hn (a : ℕ) : v.abv (a:ℚ) ≤ 1 := by simpa using ord.unit_bound v a
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul,map_mul] at hy
  exact le_antisymm (hn x) (hy.symm.le.trans (mul_le_of_le_one_right (apply_nonneg ..) (hn k)))

lemma fee_fin (v : FinPlace ℚ) {y : ℕ} (hy : 0< y) :
    fee y v.place ≤ ord v (rad y) := by
  by_cases h : v.abv (rad y:ℚ) = 1
  · have u := unit_dvd v (show y ∣ (rad y)^y from Nat.dvd_radical_pow_self hy.ne') (by rw [Nat.cast_pow,map_pow,h,one_pow])
    rw [fee_zero (v:=v.place) (x:=(y:ℚ)) u]
    exact ord.nonneg ..
  exact (penalty_le ..).trans (ord.nonunit v (by exact_mod_cast (Nat.radical_pos y).ne')
    (by simpa only [Int.cast_natCast] using h))

lemma cost_rad {y : ℕ} (hy : 0< y) : cost (y:ℚ) ≤ log (rad y:ℝ) := by
  have hm := (hasMean_arch (P:=Place ℚ) (log (rad y:ℝ))).sub
    (hasMean_log (P:=Place ℚ) (rad y:ℚ))
  rw [sub_zero] at hm
  apply (fee_mean (by exact_mod_cast hy.ne')).le hm
  intro v
  cases v with
  | inf v =>
    change fee (y:ℚ) (.inf v) ≤ arch (Place.inf v) (log (rad y:ℝ)) -
      log ((Place.inf v).abv (rad y:ℚ))
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),
      ← Int.cast_natCast (R:=ℚ) (rad y),inf_log,Int.cast_natCast,sub_self]
    exact penalty_le ..
  | fin v =>
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro he; cases he)),zero_sub]
    have h := fee_fin v hy
    rw [ord,Int.cast_natCast] at h
    exact h

#print axioms cost_rad
end
end SigmaUltralog

/-! Finite type models of the input tuples and their normalized output. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical

variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

open IntermediateField Set in
theorem makeModel {A : Type} [Finite A] (hh : Tendsto H u atTop) (y : U u) (c : A → U u)
    (yh : y ∈ small hh) (ch : ∀ a, c a ∈ small hh) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra.EssFiniteType ℚ K)
      (φ : K →+* U u) (z : K) (a : A → K),
      φ z=y ∧ (∀ i, φ (a i)=c i) ∧ Model H φ ∧
      adjoin ℚ (insert z (range a)) = ⊤ := by
  let s := insert y (range c)
  let K := adjoin ℚ s
  have fg : Algebra.EssFiniteType ℚ K :=
    essFiniteType_iff.mpr (fg_adjoin_of_finite ((Set.finite_range c).insert y))
  have h : K.toSubfield ≤ small hh := by
    apply adjoin_le_subfield
    · rintro _ ⟨q,rfl⟩
      exact SubfieldClass.ratCast_mem _ q
    rintro _ (rfl|⟨i,rfl⟩)
    · exact yh
    exact ch _
  let z : K := ⟨y,subset_adjoin ℚ s (mem_insert ..)⟩
  let a (i : A) : K := ⟨c i,subset_adjoin ℚ s (mem_insert_of_mem _ (mem_range_self _))⟩
  refine ⟨K,inferInstance,inferInstance,fg,K.val.toRingHom,z,a,rfl,fun _ => rfl,
    ⟨hh,fun w => h w.property⟩,?_⟩
  suffices t : letI : Algebra ℚ K := K.algebra'; adjoin ℚ (insert z (range a)) = ⊤ from t
  apply lift_injective K
  rw [IntermediateField.lift_top,lift_adjoin,Set.image_insert_eq,←Set.range_comp]
  rfl

def N (u : Ultrafilter ℕ) (y : ℕ → ℕ) : U u := liftQ u (fun i => (y i:ℚ))

def Z {A : Type} (u : Ultrafilter ℕ) (z : ℕ → A → ℕ) (j : A) := N u (fun i => z i j)

lemma N_ne {y : ℕ → ℕ} (u : Ultrafilter ℕ) (h : ∀ i, 0 < y i) : N u y ≠ 0 :=
  mk_ne_zero.mpr (.of_forall fun i => by exact_mod_cast (h i).ne')

lemma N_gt {y : ℕ → ℕ} (u : Ultrafilter ℕ) (h : ∀ i, 1 < y i) : N u y - 1 ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have w := (mk_eq_mk (u:=u) (x:=fun i => (y i:ℚ)) (y:=1)).mp (by rw [map_one];exact he)
  obtain ⟨i,hi⟩ := w.exists
  exact (show (1:ℚ)< y i by exact_mod_cast h i).ne' hi

lemma littleN {hh : Tendsto H u atTop} {y : ℕ → ℕ} (h : ∀ i, 0 < y i) :
    N u y ∈ little hh ↔ Tiny u H (fun i => Real.log (y i:ℝ)) := by
  rw [N,lift_little]
  simp only [fun i => log_nat (h i).ne']

variable {A : Type} [Fintype A] {a d y : ℕ → ℕ} {z : ℕ → A → ℕ}

lemma link_equation (u : Ultrafilter ℕ) (h : ∀ i, Link (a i) (d i) (y i) (z i)) :
    N u y + 1 = N u a / N u d * ∏ j, (Z u z j - 1) := by
  have e : N u d * (N u y+1) = N u a * ∏ j, (Z u z j-1) := by
    unfold Z N
    rw [← map_one (liftQ u),←map_add,←map_mul]
    simp_rw [← map_sub]
    rw [←map_prod,←map_mul]
    apply congrArg (liftQ u)
    funext i
    have t := congrArg (fun n : ℕ => (n:ℚ)) (h i).eq
    simp only [Pi.mul_apply,Pi.add_apply,Pi.one_apply,Finset.prod_apply,Pi.sub_apply]
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_prod,
      fun j => Nat.cast_sub (R:=ℚ) ((h i).zp j).le] using t
  rw [div_mul_eq_mul_div,eq_div_iff (N_ne u (fun i => (h i).dp)),mul_comm]
  exact e

#print axioms makeModel
#print axioms link_equation
end
end SigmaUltralog

/-! Read the simultaneous denominator bounds back on the integer sequence. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {K : Type} [Field K] [CharZero K] {φ : K →+* U u}
variable {A : Type} [Fintype A] {a d y : ℕ → ℕ} {z : ℕ → A → ℕ}

def gap (y : ℕ) := log (y:ℝ) - log (rad y:ℝ)

omit [CharZero K] in
lemma eval_slope (φ : K →+* U u) {x t : K} {Y T : ℕ → ℚ}
    (hy : φ x=liftQ u Y) (hz : φ t=liftQ u T) :
    φ (slope x t)=liftQ u (fun i => slope (Y i) (T i)) := by
  have e : (fun i => slope (Y i) (T i)) =
      (Y+1)/Y * (T/(T-1)) := rfl
  rw [e,slope,map_mul,map_div₀,map_div₀,map_add,map_sub,map_one,hy,hz,map_mul]
  unfold liftQ
  rw [mk_div,mk_div,map_add,map_sub,map_one]

lemma tiny_sum (hh : Tendsto H u atTop) (h : ∀ i, Link (a i) (d i) (y i) (z i))
    (ha : N u a ∈ little hh) (hd : N u d ∈ little hh) :
    Tiny u H (fun i => log ((a i:ℝ)+d i)) := by
  have ht : N u (fun i => a i+d i) ∈ little hh := by
    have e : N u (fun i => a i+d i) = N u a + N u d := by
      unfold N
      rw [←map_add]
      simp only [Nat.cast_add]
      rfl
    rw [e]
    exact add_mem ha hd
  have hp : ∀ i, 0 < a i+d i := fun i => Nat.add_pos_left (h i).hp _
  simpa only [Nat.cast_add] using (littleN hp).mp ht

variable [Algebra.EssFiniteType ℚ K]

theorem collect [Nonempty A] {I : Type} [Fintype I] (M : Model H φ)
    {x : K} {w : A → K} {b : Basis (A ⊕ I) K Ω[K⁄ℚ]}
    (B : LogBasis H φ b) (h : ∀ i, Link (a i) (d i) (y i) (z i))
    (ha : N u a ∈ little M.lim) (hd : N u d ∈ little M.lim)
    (hy : φ x=N u y) (hz : ∀ j, φ (w j)=Z u z j)
    (hn : ∀ j, slope x (w j) ≠ 0)
    (hr : ∀ j, slope x (w j)=b.repr (dlog ℚ x) (.inl j)) :
    Tiny u H (fun i => gap (y i)) := by
  let r := fun j => slope x (w j)
  have t (j : A) : φ (r j) = liftQ u (fun i => slope (y i:ℚ) (z i j:ℚ)) :=
    eval_slope φ hy (hz j)
  have he : ∀ᶠ i in u, (fun j => (φ (r j)).rep i) =
      (fun j => slope (y i:ℚ) (z i j:ℚ)) := by
    have q : ∀ᶠ i in u, ∀ j, (φ (r j)).rep i=slope (y i:ℚ) (z i j:ℚ) :=
      eventually_all.mpr fun j => by rw [t]; exact eventually_rep_mk ..
    exact q.mono fun _ hi => funext hi
  have hx : x ≠ 0 := (map_ne_zero φ).mp (by rw [hy];exact N_ne u (fun i => (h i).yp))
  have hg : ∀ᶠ i in u, Gain (fun j => (φ (r j)).rep i) (log (y i:ℝ)-log ((a i:ℝ)+d i)) := by
    filter_upwards [he] with i hi
    rw [hi]
    exact (h i).gain
  have g := B.gain M hx Sum.inl r hr hn (m:=fun i => log (y i:ℝ)-log ((a i:ℝ)+d i)) hg
  rw [hy] at g
  apply (g.add (tiny_sum M.lim h ha hd)).mono
  have ev : ∀ᶠ i in u, (N u y).rep i=(y i:ℚ) := eventually_rep_mk ..
  filter_upwards [ev] with i hi
  rw [hi,gap]
  linarith [cost_rad (h i).yp]

#print axioms collect
end
end SigmaUltralog

/-! The repeated-prime logarithmic contribution is negligible when all retained coordinates have nonnegligible height. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical

variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {A : Type} [Fintype A] {a d y : ℕ → ℕ} {z : ℕ → A → ℕ}

lemma small_output (hh : Tendsto H u atTop)
    (h : ∀ i, 0 < y i) (hy : N u y ∈ little hh) : Tiny u H (fun i => gap (y i)) := by
  apply ((littleN h).mp hy).mono
  exact .of_forall fun i => sub_le_self _ (Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ rad (y i) from Nat.radical_pos _)))

theorem active (hh : Tendsto H u atTop) (h : ∀ i, Link (a i) (d i) (y i) (z i))
    (ha : N u a ∈ little hh) (hd : N u d ∈ little hh)
    (hz : ∀ j, Z u z j ∈ small hh) (hs : ∀ j, Sparse u H (Z u z j))
    (hl : ∀ j, Z u z j ∉ little hh) : Tiny u H (fun i => gap (y i)) := by
  have he := link_equation u h
  have sm : N u a / N u d ∈ little hh := div_mem ha hd
  cases isEmpty_or_nonempty A with
  | inl emp =>
    apply small_output hh (fun i => (h i).yp)
    rw [Fintype.prod_empty,mul_one] at he
    rw [eq_sub_of_add_eq he]
    exact sub_mem sm (one_mem _)
  | inr ne =>
    obtain ⟨K,f,cz,fg,φ,c,w,ec,ew,M,gen⟩ := makeModel hh _ _ (little_le hh sm) hz
    have nc : c ≠ 0 := (map_ne_zero φ).mp (by
      rw [ec]
      exact div_ne_zero (N_ne u fun i => (h i).hp) (N_ne u fun i => (h i).dp))
    have hc : c ∈ M.L := M.mem_L.mpr (by rw [ec];exact sm)
    have hw (j) : w j ≠ 0 :=
      (map_ne_zero φ).mp (by rw [ew]; exact N_ne u (fun i => lt_trans zero_lt_one ((h i).zp j)))
    have hm (j) : w j-1 ≠ 0 :=
      (map_ne_zero φ).mp (by rw [map_sub,ew,map_one]; exact N_gt u fun i => (h i).zp j)
    have g : dSpan ℚ ((M.L : Set K) ∪ Set.range w) = ⊤ := by
      have g0 : dSpan ℚ (insert c (Set.range w)) = ⊤ :=
        dSpan_eq_top.mpr (by rw [gen]; exact top_unique (IntermediateField.le_acl _))
      exact top_unique (g0.ge.trans (dSpan_mono (Set.insert_subset (Or.inl hc)
        Set.subset_union_right)))
    have sep := coprime_sep M (z:=w) (a:=z) ew
      (fun i j => (lt_trans zero_lt_one ((h i).zp j)).ne') (fun i => (h i).cop)
      (fun j hj => hl j (by rw [←ew];exact M.mem_L.mp hj))
    obtain ⟨J,t,b,B,co⟩ := coordinates M hw (fun j => by rw [ew];exact hs j) g sep
    let x := c*(∏ j, (w j-1))-1
    have ex : x+1=c*∏ j, (w j-1) := sub_add_cancel ..
    have nx : x+1 ≠ 0 := by
      rw [ex]
      exact mul_ne_zero nc (Finset.prod_ne_zero_iff.mpr fun j _ => hm j)
    have hy : φ x = N u y := by
      apply add_right_cancel (b:=1)
      rw [←map_one φ,←map_add,ex,map_mul,ec,map_prod,map_one,he]
      simp only [map_sub,map_one,ew]
    have n : x ≠ 0 := (map_ne_zero φ).mp (by rw [hy];exact N_ne u (fun i => (h i).yp))
    exact collect M B h ha hd hy ew (fun j => slope_ne n nx (hw j) (hm j))
      (co.slope hc nc hm ex)

#print axioms active
end
end SigmaUltralog

/-! Eliminate negligible coordinates, retaining the product identity. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical

variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {A : Type} [Fintype A] {a d y : ℕ → ℕ} {z : ℕ → A → ℕ}

lemma shrink (h : ∀ i, Link (a i) (d i) (y i) (z i))
    (P : A → Prop) [DecidablePred P] (i : ℕ) :
    Link (a i * ∏ j : Subtype (fun j => ¬ P j), (z i j - 1)) (d i) (y i)
      (fun j : Subtype P => z i j) := by
  have p := h i
  refine ⟨Nat.mul_pos p.hp (Finset.prod_pos fun j _ => Nat.sub_pos_of_lt (p.zp _)),
    p.dp,p.yp,fun j => p.zp _,fun _ _ hn => p.cop (fun e => hn (Subtype.ext e)),?_⟩
  rw [p.eq,←Fintype.prod_subtype_mul_prod_subtype P (fun j => z i j-1)]
  ring

lemma N_mul (u : Ultrafilter ℕ) (x y : ℕ → ℕ) :
    N u (fun i => x i * y i) = N u x * N u y := by
  unfold N
  rw [←map_mul]
  simp only [Nat.cast_mul]
  rfl

lemma N_product (u : Ultrafilter ℕ) (hp : ∀ i j, 1 < z i j) :
    N u (fun i => ∏ j, (z i j - 1)) = ∏ j, (Z u z j - 1) := by
  unfold Z N
  rw [←map_one (liftQ u)]
  simp_rw [←map_sub]
  rw [←map_prod]
  apply congrArg (liftQ u)
  ext i
  simp only [Nat.cast_prod,Finset.prod_apply,Pi.sub_apply,Pi.one_apply]
  apply Finset.prod_congr rfl
  intro j _
  rw [Nat.cast_sub (hp i j).le,Nat.cast_one]

theorem limit_gap (hh : Tendsto H u atTop) (h : ∀ i, Link (a i) (d i) (y i) (z i))
    (ha : N u a ∈ little hh) (hd : N u d ∈ little hh)
    (hz : ∀ j, Z u z j ∈ small hh) (hs : ∀ j, Sparse u H (Z u z j)) :
    Tiny u H (fun i => gap (y i)) := by
  let P := fun j => Z u z j ∉ little hh
  let z' : ℕ → Subtype (fun j => ¬P j) → ℕ := fun i j => z i j
  have hp (i j) : 1 < z' i j := (h i).zp _
  refine active hh (shrink h P) ?_ hd (fun j => hz j) (fun j => hs j) (fun j => j.property)
  rw [N_mul,N_product u hp]
  apply mul_mem ha
  apply Subfield.prod_mem
  intro j _
  exact sub_mem (not_not.mp j.property) (one_mem _)

#print axioms limit_gap
end
end SigmaUltralog

/-! A contradiction sequence with height arbitrarily large compared with the cost of the coefficients and prime supports. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

lemma log_le_nat {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : log (x:ℝ) ≤ log (y:ℝ) :=
  Real.log_le_log (by positivity) (by exact_mod_cast h)

lemma log_four {x : ℕ} (hx : 4 ≤ x) : 1 ≤ log (x:ℝ) := by
  have t := log_le_nat (by decide : 0 < (2:ℕ)^2) (show (2:ℕ)^2 ≤ x by omega)
  rw [Nat.cast_pow,Real.log_pow] at t
  norm_num at t
  linarith [Real.log_two_gt_d9]

lemma Link.z_le {A : Type} [Fintype A] {a d y : ℕ} {z : A → ℕ}
    (h : Link a d y z) (hy : 4 ≤ y) (hd : d ≤ y) (j : A) : z j ≤ y ^ 3 := by
  have t : z j - 1 ≤ ∏ k, (z k-1) := Finset.single_le_prod (f:=fun k => z k-1)
    (fun k _ => Nat.sub_pos_of_lt (h.zp k)) (Finset.mem_univ j)
  have e := t.trans (Nat.le_mul_of_pos_left _ h.hp)
  rw [←h.eq] at e
  have q := e.trans (Nat.mul_le_mul_right (y+1) hd)
  have t3 : y*(y+1)+1 ≤ y^3 := by nlinarith [Nat.mul_le_mul_right (y^2) hy]
  omega

variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {B : ℕ → ℕ}
variable {A : Type} [Fintype A] {a d y : ℕ → ℕ} {z : ℕ → A → ℕ}

lemma scales (tl : Tendsto Nat.cast u (atTop : Filter ℝ))
    (hb : ∀ i, 4 ≤ B i) (big : ∀ i, B i ^ (i+1) < y i) :
    Tendsto (fun i => log (y i:ℝ)) u atTop ∧
      Tiny u (fun i => log (y i:ℝ)) (fun i => log (B i:ℝ)) := by
  have e (i : ℕ) : ((i:ℝ)+1)*log (B i:ℝ) ≤ log (y i:ℝ) := by
    have bp : 0 < B i := by have := hb i; omega
    have h := log_le_nat (by positivity) (big i).le
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Real.log_pow] using h
  constructor
  · apply tendsto_atTop_mono _ tl
    intro i
    exact (le_add_of_nonneg_right zero_le_one).trans
      ((le_mul_of_one_le_right (by positivity) (log_four (hb i))).trans (e i))
  intro ε hε
  filter_upwards [tl.eventually (eventually_ge_atTop (1/ε))] with i hi
  have b : 1 ≤ ε*((i:ℝ)+1) :=
    (div_le_iff₀' hε).mp (hi.trans (le_add_of_nonneg_right zero_le_one))
  calc
    _ ≤ (ε*((i:ℝ)+1))*log (B i:ℝ) := le_mul_of_one_le_left
      (zero_le_one.trans (log_four (hb i))) b
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (e i) hε.le

theorem sublinear (tl : Tendsto Nat.cast u (atTop : Filter ℝ))
    (h : ∀ i, Link (a i) (d i) (y i) (z i))
    (hb : ∀ i, 4 ≤ B i) (ha : ∀ i, a i ≤ B i) (hd : ∀ i, d i ≤ B i)
    (hr : ∀ i j, rad (z i j) ≤ B i) (big : ∀ i, B i ^ (i+1) < y i) :
    Tiny u (fun i => log (y i:ℝ)) (fun i => gap (y i)) := by
  obtain ⟨hh,bt⟩ := scales tl hb big
  apply limit_gap hh h
  · exact (littleN (fun i => (h i).hp)).mpr (bt.mono
      (.of_forall fun i => log_le_nat (h i).hp (ha i)))
  · exact (littleN (fun i => (h i).dp)).mpr (bt.mono
      (.of_forall fun i => log_le_nat (h i).dp (hd i)))
  · intro j
    apply mk_mem_bddHeight.mpr
    refine ⟨3,.of_forall fun i => ?_⟩
    have by' := (Nat.le_self_pow (by omega : i+1 ≠ 0) (B i)).trans (big i).le
    have h0 := lt_trans zero_lt_one ((h i).zp j)
    rw [log_nat h0.ne']
    have t := log_le_nat h0 ((h i).z_le ((hb i).trans by') ((hd i).trans by') j)
    rw [Nat.cast_pow,Real.log_pow] at t
    norm_num at t
    exact t
  intro j
  apply sparse_mk.mpr
  apply bt.mono
  exact .of_forall fun i =>
    (cost_rad (lt_trans zero_lt_one ((h i).zp j))).trans (log_le_nat
      (show 0 < rad (z i j) from Nat.radical_pos _) (hr i j))

#print axioms sublinear
end
end SigmaUltralog

/-! An absolute polynomial alternative for the radical of a product of shifts minus one. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

lemma high_gap {y t : ℕ} (hy : 0< y) (bad : y * (rad y)^t ≤ y^t) :
    log (y:ℝ) ≤ t * gap y := by
  have rp : 0 < rad y := Nat.radical_pos y
  have h := log_le_nat (by positivity) bad
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at h
  unfold gap
  linarith

theorem uniform (A : Type) [Fintype A] {t : ℕ} (ht : 0 < t) :
    ∃ C : ℕ, 0 < C ∧ ∀ (a d y : ℕ) (z : A → ℕ), Link a d y z →
      ∀ B : ℕ, 4 ≤ B → a ≤ B → d ≤ B → (∀ j, rad (z j) ≤ B) →
      B^C < y → y^t < y*(rad y)^t := by
  by_contra! fail
  choose a d y z h B hb ha hd hr big bad using
    fun i : ℕ => fail (i+1) (Nat.succ_pos _)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto Nat.cast u (atTop : Filter ℝ) :=
    tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)
  have sm := sublinear tl h hb ha hd hr big
  have hh := (scales tl hb big).1
  have q := sm.mul hh (by positivity : 0 ≤ (t:ℝ))
  obtain ⟨i,hi,hp⟩ := ((q (1/2) (by norm_num)).and
    (hh.eventually (eventually_gt_atTop 0))).exists
  linarith [high_gap (h i).yp (bad i)]

theorem uniform_count (k : ℕ) {t : ℕ} (ht : 0< t) :
    ∃ C : ℕ, 0 < C ∧ ∀ (A : Type) [Fintype A], Fintype.card A ≤ k →
      ∀ (a d y : ℕ) (z : A → ℕ), Link a d y z →
        ∀ B : ℕ, 4 ≤ B → a ≤ B → d ≤ B → (∀ j, rad (z j) ≤ B) →
        B^C < y → y^t < y*(rad y)^t := by
  choose C hp h using fun n : ℕ => uniform (Fin n) ht
  let m := ∑ i ∈ Finset.range (k+1), C i
  refine ⟨m+1,Nat.succ_pos _,?_⟩
  intro A inst hc a d y z hw B hb ha hd hr big
  let e := (Fintype.equivFin A).symm
  have l : Link a d y (z ∘ e) := by
    refine ⟨hw.hp,hw.dp,hw.yp,fun _ => hw.zp _,fun _ _ hne =>
      hw.cop (fun he => hne (e.injective he)),?_⟩
    rw [hw.eq]
    exact congrArg (a * ·) (Fintype.prod_equiv e (fun i => z (e i) - 1)
      (fun j => z j - 1) (fun _ => rfl)).symm
  have sm : C (Fintype.card A) ≤ m := Finset.single_le_sum (f:=C) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))
  exact h _ a d y _ l B hb ha hd (fun _ => hr _)
    ((Nat.pow_le_pow_right (by omega) (sm.trans (Nat.le_succ _))).trans_lt big)

#print axioms uniform
#print axioms uniform_count
end
end SigmaUltralog

/-! A uniform radical estimate for a fixed number of varying prime powers and an arbitrary coprime cofactor. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma sigma_le (m : ℕ) : σ 1 m ≤ m^2 := by
  rw [sigma_one_apply,pow_two]
  calc
    _ ≤ ∑ _ ∈ m.divisors, m := Finset.sum_le_sum fun _ h => Nat.divisor_le h
    _ = m.divisors.card*m := by simp
    _ ≤ _ := Nat.mul_le_mul_right m (Nat.card_divisors_le_self _)

lemma sigma_ge {x : ℕ} (hx : 1 < x) : x+1 ≤ σ 1 x := by
  have sub : ({x,1} : Finset ℕ) ⊆ x.divisors := by
    simp [Finset.insert_subset_iff,Nat.mem_divisors,show x≠0 by omega]
  have h := Finset.sum_le_sum_of_subset (f:=id) sub
  simpa [hx.ne',←sigma_one_apply] using h

variable {A : Type} [Fintype A] {p : A → ℕ} {m y : ℕ}

lemma link_sigma (e : A → ℕ) (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hm : 0< m) (hc : ∀ i, m.Coprime (p i)) (hy : 0< y)
    (he : y+1 = σ 1 (m * ∏ i, p i^e i)) :
    Link (σ 1 m) (∏ i, (p i-1)) y (fun i => p i^(e i+1)) := by
  have pair : Pairwise fun i j => (p i).Coprime (p j) :=
    fun i j hn => (Nat.coprime_primes (hp _) (hp _)).mpr (hi.ne hn)
  refine ⟨sigma_pos 1 _ hm.ne',Finset.prod_pos fun i _ => Nat.sub_pos_of_lt (hp i).one_lt,
    hy,fun i => Nat.one_lt_pow (Nat.succ_ne_zero _) (hp i).one_lt,fun _ _ h =>
      (pair h).pow _ _,?_⟩
  have cp : m.Coprime (∏ i, p i ^ e i) :=
    Nat.Coprime.prod_right fun i _ => (hc i).pow_right _
  rw [he,isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_prod (fun i => p i^e i) Finset.univ
      (fun _ _ _ _ h => (pair h).pow _ _),mul_comm,mul_assoc,←Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [sigma_one_apply_prime_pow (hp j),geom_sum_mul_of_one_le (hp j).pos]

lemma rad_prime_power {q : ℕ} (hq : q.Prime) (e : ℕ) : rad (q^(e+1))=q := by
  rw [rad,Nat.radical_eq_prod_primeFactors,Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) hq]
  simp

theorem sigma_bound (k : ℕ) {t : ℕ} (ht : 0< t) :
    ∃ C : ℕ, 0 < C ∧ ∀ (A : Type) [Fintype A], Fintype.card A ≤ k →
      ∀ (p e : A → ℕ) (m y : ℕ), (∀ i, (p i).Prime) → Function.Injective p →
        0< m → (∀ i, m.Coprime (p i)) → y+1 = σ 1 (m * ∏ i, p i^e i) →
        (2*m*∏ i, p i)^C < y → y^t < y*(rad y)^t := by
  obtain ⟨C,hp,h⟩ := uniform_count k ht
  refine ⟨2*C,by positivity,?_⟩
  intro A inst hk p e m y pr inj hm cp st big
  have pos : 0 < ∏ i, p i := Finset.prod_pos fun i _ => (pr i).pos
  let M := 2*m*∏ i, p i
  have le1 : 2*m ≤ M := Nat.le_mul_of_pos_right _ pos
  have le2 : ∏ i, p i ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have two : 2 ≤ M := by omega
  have sq : M ≤ M^2 := Nat.le_self_pow (by decide) _
  have l := link_sigma e pr inj hm cp (lt_of_le_of_lt (Nat.zero_le _) big) st
  apply h _ hk _ _ _ _ l (M^2) (by nlinarith)
  · exact (sigma_le m).trans (Nat.pow_le_pow_left (by omega) _)
  · exact (Finset.prod_le_prod (fun i _ => Nat.sub_le (p i) 1)).trans (le2.trans sq)
  · intro i
    rw [rad_prime_power (pr i)]
    exact (Finset.single_le_prod (f:=p) (fun j _ => (pr j).pos)
      (Finset.mem_univ i)).trans (le2.trans sq)
  rw [←pow_mul]
  exact big

#print axioms link_sigma
#print axioms sigma_bound
end
end SigmaUltralog

/-! Bounded prime count and the full radical of the input. An estimate for primes occurring exactly once, even after removal of the old support. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open Finset

theorem input_bound (k : ℕ) {t : ℕ} (ht : 0 < t) :
    ∃ C : ℕ, 0 < C ∧ ∀ x y : ℕ, 0< x → x.primeFactors.card ≤ k →
      y+1=σ 1 x → (2*rad x)^C < y → y^t < y*(rad y)^t := by
  obtain ⟨C,hp,h⟩ := sigma_bound k ht
  refine ⟨C,hp,?_⟩
  intro x y hx hk he hy
  let A := ↥x.primeFactors
  let p : A → ℕ := Subtype.val
  let e (i : A) := x.factorization (p i)
  have eq : x = 1 * ∏ i, p i^e i := by
    rw [one_mul]
    exact (Nat.prod_primeFactors_pow_factorization hx.ne').trans
      (Finset.prod_attach x.primeFactors (fun j => j ^ x.factorization j)).symm
  have r : rad x=∏ i, p i := by
    rw [rad,Nat.radical_eq_prod_primeFactors]
    exact (Finset.prod_attach x.primeFactors id).symm
  apply h A (by simpa [A] using hk) p e 1 y (fun i => Nat.prime_of_mem_primeFactors i.property)
    Subtype.val_injective one_pos (fun _ => Nat.coprime_one_left _) (he.trans (congrArg (σ 1) eq))
  rwa [mul_one,←r]

def singles (y : ℕ) := ∏ p ∈ y.primeFactors.filter (fun p => y.factorization p=1),p

lemma rad_le (y : ℕ) (yp : 0< y) : rad y^2 ≤ singles y*y := by
  have e (p : ℕ) (hp : p ∈ y.primeFactors) :
      p^2 ≤ (if y.factorization p=1 then p else 1)*p^y.factorization p := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have a := pr.factorization_pos_of_dvd yp.ne' (Nat.dvd_of_mem_primeFactors hp)
    split_ifs with h
    · rw [h,pow_one,pow_two]
    rw [one_mul]
    exact Nat.pow_le_pow_right pr.pos (by omega)
  unfold rad singles
  rw [Nat.radical_eq_prod_primeFactors]
  rw [←prod_pow,prod_filter]
  conv_rhs => rhs; rw [Nat.prod_primeFactors_pow_factorization yp.ne']
  rw [←prod_mul_distrib]
  gcongr with p hp
  exact e p hp


def newPart (x y : ℕ) :=
  ∏ p ∈ (y.primeFactors.filter (fun p => y.factorization p=1)).filter (fun p => ¬ p ∣ x),p

lemma new_part {x : ℕ} (hx : 0< x) (y : ℕ) : singles y ≤ rad x * newPart x y := by
  let R := y.primeFactors.filter (fun p => y.factorization p=1)
  let S := R.filter (fun p => p ∣ x)
  have sub : S ⊆ x.primeFactors := by
    intro p h
    obtain ⟨hr,d⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1,d,hx.ne'⟩
  have b : (∏ p ∈ S,p) ≤ rad x := by
    rw [rad,Nat.radical_eq_prod_primeFactors]
    exact prod_le_prod_of_subset_of_one_le sub fun _ h _ => (Nat.prime_of_mem_primeFactors h).pos
  have eq : singles y=(∏ q ∈ S,q)*newPart x y :=
    (prod_filter_mul_prod_filter_not R (fun q => q ∣ x) id).symm
  rw [eq]
  exact Nat.mul_le_mul_right _ b

lemma from_rad {t y : ℕ} (hy : 0< y) (ht : 0< t)
    (h : y^(2*t) < y*(rad y)^(2*t)) : y^(t-1) < (singles y)^t := by
  by_contra! bad
  apply h.not_ge
  calc
    _ = y*(rad y^2)^t := by rw [pow_mul]
    _ ≤ y*(singles y*y)^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rad_le _ hy) t)
    _ ≤ y*(y^(t-1)*y^t) := by rw [mul_pow];gcongr
    _ = _ := by rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel ht,←pow_add,two_mul]

theorem fresh (k : ℕ) {t : ℕ} (ht : 0< t) :
    ∃ C : ℕ, 0< C ∧ ∀ x y : ℕ, 0< x → x.primeFactors.card ≤ k → y+1=σ 1 x →
      (2*rad x)^C < y → y^(t-1) < newPart x y^t := by
  obtain ⟨C,hp,h⟩ := input_bound k (by omega : 0 < 2*(2*t))
  refine ⟨max C (2*t),hp.trans_le (le_max_left ..),?_⟩
  intro x y hx hk he big
  have xp : 0 < rad x := Nat.radical_pos _
  have hy := lt_of_le_of_lt (Nat.zero_le _) big
  have sm : (rad x)^(2*t) ≤ y :=
    (Nat.pow_le_pow_left (show rad x ≤ 2*rad x by omega) _).trans
      ((Nat.pow_le_pow_right (by positivity) (le_max_right ..)).trans big.le)
  have hs := from_rad hy (by omega : 0 < 2*t) (h x y hx hk he
    ((Nat.pow_le_pow_right (by positivity) (le_max_left ..)).trans_lt big))
  by_contra! bad
  apply hs.not_ge
  calc
    _ ≤ (rad x*newPart x y)^(2*t) := Nat.pow_le_pow_left (new_part hx _) _
    _ ≤ y*(y^(t-1))^2 := by
      rw [mul_pow]
      apply Nat.mul_le_mul sm
      rw [mul_comm 2 t,pow_mul]
      exact Nat.pow_le_pow_left bad 2
    _ = _ := by rw [←pow_mul,←pow_succ',show (t-1)*2+1=2*t-1 by omega]

#print axioms input_bound
#print axioms fresh
end
end SigmaUltralog

/-! The primes of multiplicity one outside the input have almost full height even when the residual cofactor has many distinct factors. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def Concentrated (k C x y : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Fintype.card A ≤ k) (p e : A → ℕ) (m : ℕ),
    (∀ i, (p i).Prime) ∧ Function.Injective p ∧ 0< m ∧ (∀ i, m.Coprime (p i)) ∧
    x=m*∏ i, p i^e i ∧ (2*m*∏ i, p i)^C < y

lemma by_count {x y k C : ℕ} (hx : 0< x) (hk : x.primeFactors.card ≤ k)
    (hy : (2*rad x)^C < y) : Concentrated k C x y := by
  let A := ↥x.primeFactors
  let p : A → ℕ := Subtype.val
  let e (i : A) := x.factorization (p i)
  refine ⟨A,inferInstance,by simpa [A] using hk,p,e,1,fun i =>
    Nat.prime_of_mem_primeFactors i.property,Subtype.val_injective,one_pos,
    fun _ => Nat.coprime_one_left _,?_,?_⟩
  · rw [one_mul]
    exact (Nat.prod_primeFactors_pow_factorization hx.ne').trans
      (Finset.prod_attach x.primeFactors (fun j => j ^ x.factorization j)).symm
  have r : rad x=∏ i, p i := by
    rw [rad,Nat.radical_eq_prod_primeFactors]
    exact (Finset.prod_attach x.primeFactors id).symm
  rwa [mul_one,←r]

lemma rad_cofactor {m : ℕ} (hm : 0< m) {A : Type} [Fintype A] {p : A → ℕ}
    (hp : ∀ i, (p i).Prime) (e : A → ℕ) :
    rad (m*∏ i, p i^e i) ≤ m*∏ i, p i := by
  have pos : 0 < m*∏ i, p i := Nat.mul_pos hm (Finset.prod_pos fun _ _ => (hp _).pos)
  apply Nat.le_of_dvd pos
  rw [rad,Nat.radical_dvd_iff pos.ne']
  intro q hq
  have pr := Nat.prime_of_mem_primeFactors hq
  apply Nat.mem_primeFactors.mpr
  refine ⟨pr,?_,pos.ne'⟩
  rcases pr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with h|h
  · exact dvd_mul_of_dvd_left h _
  obtain ⟨i,hi,d⟩ := (pr.prime.dvd_finsetProd_iff _).mp h
  exact dvd_mul_of_dvd_right ((pr.dvd_of_dvd_pow d).trans (Finset.dvd_prod_of_mem p hi)) _

theorem transfer (k : ℕ) {t : ℕ} (ht : 0< t) :
    ∃ C : ℕ, 0< C ∧ ∀ x y : ℕ, y+1=σ 1 x → Concentrated k C x y →
      y^(t-1) < newPart x y^t := by
  obtain ⟨C,hp,h⟩ := sigma_bound k (by omega : 0 < 2*(2*t))
  refine ⟨max C (2*t),hp.trans_le (le_max_left ..),?_⟩
  intro x y he s
  obtain ⟨A,inst,hk,p,e,m,pr,inj,hm,cp,rfl,big⟩ := s
  have xp : 0 < m*∏ i, p i^e i := Nat.mul_pos hm (Finset.prod_pos fun i _ => pow_pos (pr i).pos _)
  have bp : 0 < 2*m*∏ i, p i := Nat.mul_pos (by positivity) (Finset.prod_pos fun _ _ => (pr _).pos)
  have hy := lt_of_le_of_lt (Nat.zero_le _) big
  have sm : rad (m * ∏ i, p i ^ e i) ^ (2*t) ≤ y :=
    (Nat.pow_le_pow_left ((rad_cofactor hm pr e).trans (Nat.mul_le_mul_right _
      (show m ≤ 2*m by omega))) _).trans
      ((Nat.pow_le_pow_right bp (le_max_right ..)).trans big.le)
  have hs := from_rad hy (by omega : 0 < 2*t) (h A hk p e m y pr inj hm cp he
    ((Nat.pow_le_pow_right bp (le_max_left ..)).trans_lt big))
  by_contra! bad
  apply hs.not_ge
  calc
    _ ≤ (rad (m*∏ i, p i^e i)*newPart (m*∏ i, p i^e i) y)^(2*t) :=
      Nat.pow_le_pow_left (new_part xp _) _
    _ ≤ y*(y^(t-1))^2 := by
      rw [mul_pow]
      apply Nat.mul_le_mul sm
      rw [mul_comm 2 t,pow_mul]
      exact Nat.pow_le_pow_left bad 2
    _ = _ := by rw [←pow_mul,←pow_succ',show (t-1)*2+1=2*t-1 by omega]

#print axioms transfer
#print axioms by_count
end
end SigmaUltralog

/-! Application to the unitary-divisor hypothesis. The new prime is absent from its predecessor. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open SigmaVojta.Orbit

lemma chosen {x y t : ℕ} (hy : 1< y) (ht : 0< t) (a : Allowed y) (b : Allowed (σ 1 y-1))
    (large : y^(t-1) < newPart x y^t) :
    ∃ p c : ℕ, p.Prime ∧ p%12=1 ∧ ¬p ∣ x ∧ p.Coprime c ∧ y=p*c^2 ∧ (c^2)^t < y := by
  let S := (y.primeFactors.filter (fun p => y.factorization p=1)).filter (fun p => ¬p ∣ x)
  have hp : 0< y := by omega
  have hn : S.Nonempty := by
    by_contra h
    have e : newPart x y=1 := by
      change (∏ p ∈ S, p) = 1
      rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.prod_empty]
    rw [e,one_pow] at large
    exact large.not_ge (pow_pos hp _)
  obtain ⟨p,hp'⟩ := hn
  have prop (q : ℕ) (h : q ∈ S) : q.Prime ∧ y.factorization q=1 ∧ ¬q ∣ x := by
    obtain ⟨h0,n⟩ := Finset.mem_filter.mp h
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h0
    exact ⟨Nat.prime_of_mem_primeFactors h1,h2,n⟩
  obtain ⟨pr,ep,n⟩ := prop _ hp'
  have po : Odd (y.factorization p) := ep.symm ▸ odd_one
  have he : S = {p} := by
    ext q
    rw [Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨r,e,_⟩ := prop _ h
      exact unique_odd_exponent hp.ne' a b r pr (by rw [e];exact odd_one) po
    rintro rfl
    exact hp'
  have ns : ¬IsSquare y := by
    rintro ⟨w,hw⟩
    rw [hw,←pow_two,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at ep
    omega
  obtain ⟨q,e,c,qr,res,_,co,eq,qe,eo⟩ := normal_form hp.ne' a b ns
  have qeq := unique_odd_exponent hp.ne' a b qr pr (by rw [qe];exact eo) po
  subst q
  have e1 : e=1 := qe.symm.trans ep
  rw [e1,pow_one] at eq
  have t1 : newPart x y=p := by
    change (∏ i ∈ S, i) = p
    rw [he,Finset.prod_singleton]
  rw [t1] at large
  refine ⟨p,c,qr,res,n,co,eq,?_⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p^t))
  rw [←mul_pow,←eq]
  exact (show y^t=y^(t-1)*y by rw [←pow_succ,Nat.sub_add_cancel ht]).trans_lt
    (Nat.mul_lt_mul_of_pos_right large hp)

theorem direct (k t : ℕ) (ht : 0< t) :
    ∃ C : ℕ, 0< C ∧ ∀ n : ℕ, 1< n →
      (∀ i a b : ℕ, (fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
        a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
      let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
      (∃ i, Squarefree (x i)) ∨ ∀ i, Concentrated k C (x i) (x (i+1)) →
        ∃ p c : ℕ, p.Prime ∧ p%12=1 ∧ ¬p ∣ x i ∧ p.Coprime c ∧ 1< c ∧
          x (i+1)=p*c^2 ∧ (c^2)^t < x (i+1) := by
  obtain ⟨C,hp,h⟩ := transfer k ht
  refine ⟨C,hp,?_⟩
  intro n hn ok x
  by_cases done : ∃ i, Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1< x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  right
  intro i big
  have ed : x (i+1)+1=σ 1 (x i) := by
    rw [step,Nat.sub_add_cancel (sigma_pos 1 _ (Nat.zero_lt_of_lt (gt i)).ne')]
  obtain ⟨p,c,pr,r,pn,co,v,w⟩ := chosen (gt (i+1)) ht (ok (i+1))
    (by rw [←step];exact ok _) (h _ _ ed big)
  refine ⟨p,c,pr,r,pn,co,?_,v,w⟩
  by_contra! bad
  have pos := gt (i+1)
  interval_cases c
  · simp at v
    omega
  simp at v
  exact done ⟨i+1,v.symm ▸ pr.squarefree⟩

#print axioms chosen
#print axioms direct
end
end SigmaUltralog
