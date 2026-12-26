import Mathlib
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.ABC.HeightBounds
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import SigmaParulaAll

/-! A uniform time bound for the spike model via the joint radical inequality over number fields. -/

/- One unit of radical cost is paid by the inverse square root at every good finite place. -/

namespace SigmaLinnet
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.ABC
variable {K : Type} [Field K] [NumberField K]
variable {x y z a b : K} {n t : ℕ}

lemma below_one (v : FinPlace K) (e : 1-z=b*y^2) (u : v.abv z=1) (w : v.abv b=1)
    (p : v.abv (1-z)≠1) : v.abv y < 1 := by
  have l : v.abv (1-z) ≤ 1 := by
    rw [sub_eq_add_neg]
    simpa [u] using v.isNonarchimedean 1 (-z)
  have i := lt_of_le_of_ne l p
  rw [e,map_mul,map_pow,w,one_mul] at i
  exact lt_of_not_ge fun h => i.not_ge (one_le_pow₀ h)

lemma fee (v : FinPlace K) (d : z≠1) (e : 1-z=b*y^2) (u : v.abv z=1) (w : v.abv b=1)
    (p : v.abv (1-z)≠1) :
    step v.place ≤ Real.log (max (v.abv y⁻¹) 1) := by
  have f : y≠0 := by
    rintro rfl
    rw [zero_pow (by decide : 2≠0),mul_zero] at e
    exact d (sub_eq_zero.mp e).symm
  have h : 1 < v.abv y⁻¹ := by
    rw [map_inv₀]
    exact one_lt_inv₀ (v.abv.pos f) |>.mpr (below_one v e u w p)
  have i : v.step ≤ v.abv y⁻¹ := le_of_not_gt (fun g =>
    h.not_ge ((v.abv_lt_step_iff y⁻¹).mp g))
  rw [step_eq_log]
  exact Real.log_le_log v.step_pos (i.trans (le_max_left _ _))

#print axioms below_one
#print axioms fee

end
end SigmaLinnet

/- The exceptional places depend only on the two coefficients, not the exponent or the solution. -/

namespace SigmaLinnet
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.ABC
variable {K : Type} [Field K] [NumberField K]
variable {x y z a b : K} {n t : ℕ}

open scoped Classical

def bad (a b : K) (v : Place K) : ℝ :=
  if v.abv a=1 ∧ v.abv b=1 ∧ v.abv 4=1 then 0 else step v

lemma bad_light (p : a≠0) (q : b≠0) : Light (bad a b) := by
  apply light_iff_eventually.mpr
  filter_upwards [Place.eventually_one p, Place.eventually_one q,
    Place.eventually_one (by norm_num : (4:K)≠0)] with v ha hb hc
  exact ite_eq_left ⟨ha,hb,hc⟩

lemma local_bound (v : Place K) (d : z≠1) (e : 1-z=b*y^2) (c : z=a*4^t) :
    jointRad (fun _ : Unit => z) v ≤
      bad a b v + Real.log (max (v.abv y⁻¹) 1) := by
  have h : 0 ≤ Real.log (max (v.abv y⁻¹) 1) := Real.log_nonneg (le_max_right _ _)
  unfold bad jointRad
  by_cases i : v.abv a=1 ∧ v.abv b=1 ∧ v.abv 4=1
  · rw [ite_eq_left i,zero_add]
    have u : v.abv z=1 := by rw [c,map_mul,map_pow,i.1,i.2.2,one_pow,mul_one]
    split
    · exact h
    next g =>
      have j : v.abv (1-z)≠1 := fun k => g (fun _ => ⟨u,k⟩)
      cases v with
      | inf v => exact h
      | fin v => exact fee v d e u i.2.1 j
  rw [ite_eq_right i]
  split
  · exact add_nonneg (step_nonneg v) h
  exact le_add_of_nonneg_right h

#print axioms bad_light
#print axioms local_bound

end
end SigmaLinnet

/- Mean radical cost is bounded by half the height plus a coefficient-dependent term. -/

namespace SigmaLinnet
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.ABC
variable {K : Type} [Field K] [NumberField K]
variable {x y z a b : K} {n t : ℕ}

lemma radical (d₀ : z≠0) (d : z≠1) (e : 1-z=b*y^2) (c : z=a*4^t)
    (p : a≠0) (q : b≠0) :
    mean (jointRad (fun _ : Unit => z)) ≤ mean (bad a b) + height y := by
  have h := hasMean_height_div y⁻¹ 1
  simp only [div_one,height_inv,map_one] at h
  have l := light_jointRad (z:=fun _ : Unit => z) (fun _ => d₀) (fun _ => d)
  exact l.hasMean.le ((bad_light p q).hasMean.add h) (fun v => local_bound v d e c)

lemma square_height (q : b≠0) (e : 1-z=b*y^2) :
    2*height y ≤ Real.log 2 + height z + height b := by
  have h := height_div_le (1-z) b
  rw [e,mul_div_cancel_left₀ _ q,height_pow] at h
  have j := height_sub_le (1:K) z
  rw [height_one,zero_add] at j
  rw [← e] at h
  push_cast at h
  exact h.trans (add_le_add_left j _)

lemma bound (d₀ : z≠0) (d : z≠1) (e : 1-z=b*y^2) (c : z=a*4^t)
    (p : a≠0) (q : b≠0) {C : ℝ}
    (w : (1-1/4)*height z ≤ mean (jointRad (fun _ : Unit => z)) + C) :
    height z ≤ 4*(mean (bad a b)+C)+2*(Real.log 2+height b) := by
  linarith only [radical d₀ d e c p q,square_height q e,w]

#print axioms radical
#print axioms square_height
#print axioms bound

end
end SigmaLinnet

/- The exceptional hypersurface for one variable excludes only finitely many exponents along a nonzero geometric progression. -/

namespace SigmaLinnet
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.ABC
variable {K : Type} [Field K] [NumberField K]
variable {x y z a b : K} {n t : ℕ}

lemma inj (p : a≠0) : Function.Injective (fun n : ℕ => a*4^n) := by
  intro m n e
  have f : (4:K)^m=4^n := mul_left_cancel₀ p e
  apply (pow_right_strictMono₀ (by decide : (1:ℕ)<4)).injective
  exact_mod_cast f

lemma exceptional {P : MvPolynomial Unit ℚ} (d : P≠0) (p : a≠0) :
    {n : ℕ | MvPolynomial.aeval (fun _ : Unit => a*4^n) P=0}.Finite := by
  let Q := MvPolynomial.uniqueAlgEquiv ℚ Unit P
  have k : Q≠0 := (map_ne_zero_iff _ (MvPolynomial.uniqueAlgEquiv ℚ Unit).injective).mpr d
  have r : {x : K | Polynomial.aeval x Q=0}.Finite := SigmaParula.roots_finite k
  refine (r.preimage (inj p).injOn).subset ?_
  intro n h
  have e := MvPolynomial.eval₂_uniqueAlgEquiv (f:=P) (φ:=algebraMap ℚ K)
    (a:=fun _ : Unit => a*4^n)
  exact e.trans h

lemma collision (p : a≠0) : {n : ℕ | a*4^n=1}.Finite :=
  Set.Subsingleton.finite (fun _ e _ f => inj p (Eq.trans e (Eq.symm f)))

#print axioms inj
#print axioms exceptional
#print axioms collision

end
end SigmaLinnet

/- Finiteness of the exponents with bounded absolute height. -/

namespace SigmaLinnet
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.ABC
variable {K : Type} [Field K] [NumberField K]
variable {x y z a b : K} {n t : ℕ}

lemma height_four (F : Type) [Field F] [NumberField F] : 0 < height (4:F) := by
  have i := height_intCast F 4
  norm_num at i
  rw [i]
  apply Real.log_pos
  norm_num [Int.norm_eq_abs]

lemma growth (p : a≠0) (t : ℕ) : (t:ℝ)*height (4:K) ≤ height (a*4^t)+height a := by
  have u := height_div_le (a*4^t) a
  rw [mul_div_cancel_left₀ _ p,height_pow] at u
  exact u

theorem short (p : a≠0) (C : ℝ) :
    {t : ℕ | height (a*4^t) ≤ C}.Finite := by
  obtain ⟨n,k⟩ := exists_nat_gt ((C+height a)/height (4:K))
  refine (Set.finite_Iic n).subset ?_
  intro t i
  have e : (t:ℝ) ≤ n := ((le_div_iff₀ (height_four K)).mpr
    ((growth p t).trans (add_le_add_left i _))).trans k.le
  exact_mod_cast e

#print axioms height_four
#print axioms growth
#print axioms short

end
end SigmaLinnet

/- The square test over every number field, obtained from the joint radical bound. -/

namespace SigmaLinnet
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.ABC
variable {K : Type} [Field K] [NumberField K]
variable {x y z a b : K} {n t : ℕ}

theorem powers (K : Type) [Field K] [NumberField K] : SigmaParula.FinitePowers K := by
  intro a b p q
  obtain ⟨P,d,w⟩ := jointRadicalBound Unit (1/4) (by norm_num)
  obtain ⟨C,i⟩ := w 1 (by norm_num)
  let D := C * OAI.NumberTheory.Vojta.Unbounded.cost 1 K
  let B := 4*(mean (bad a b)+D)+2*(Real.log 2+height b)
  refine ((exceptional d p).union ((collision p).union (short p B))).subset ?_
  rintro t ⟨y,e⟩
  by_cases g : MvPolynomial.aeval (fun _ : Unit => a*4^t) P=0
  · exact .inl g
  right
  by_cases s : a*4^t=1
  · exact .inl s
  right
  have j := mul_ne_zero p (pow_ne_zero t (show (4:K)≠0 by norm_num))
  have h := i K (fun _ => a*4^t) g (fun _ => j) (fun _ => s)
  exact bound (C:=D) j s e rfl p q (by simpa [D] using h)

theorem within : SigmaParula.Within SigmaParula.Base := by
  intro E e
  have : NumberField E := ⟨⟩
  exact powers E

theorem uniform {P : Polynomial ℚ} (p : P≠0) :
    ∃ M : ℕ, ∀ (F : Type*) [Field F] [CharZero F] (x : F) (n : ℕ),
      Polynomial.aeval x P=0 → SigmaParula.Window x n → n≤ M :=
  SigmaParula.uniform within p

#print axioms powers
#print axioms within
#print axioms uniform

end
end SigmaLinnet
