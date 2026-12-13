import SigmaRankAll
import Mathlib
import SigmaThreeMinAll
import SigmaPairTarget

/-! A prime square at a simple root gives a local gain at the places of the prime. Here the marked integer can even be composite. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

structure Row (x : ℕ) (y s : ℤ) (r : ℕ) : Prop where
  xp : 0 < x
  yp : y ≠ 0
  sp : s ≠ 0
  dv : r^2 ∣ y.natAbs
  co : r.Coprime (s.natAbs*x)

lemma Row.rp (h : Row x y s r) : 0 < r := by
  have p := Nat.pos_of_dvd_of_pos h.dv (Int.natAbs_pos.mpr h.yp)
  by_contra! z
  simp [show r=0 by omega] at p

lemma abs_same (v : FinPlace ℚ) (s : ℤ) : v.abv (s.natAbs:ℚ)=v.abv (s:ℚ) := by
  rcases Int.natAbs_eq_iff.mp (rfl : s.natAbs=s.natAbs) with e|e
  · exact congrArg v.abv (by rw [←Int.cast_natCast (R:=ℚ) s.natAbs,e.symm] : (s.natAbs:ℚ)=(s:ℚ))
  have g : (s:ℚ)= -(s.natAbs:ℚ) := by exact_mod_cast e
  exact (congrArg v.abv g).trans (AbsoluteValue.map_neg ..) |>.symm

def ratio {R : Type} [Field R] (x y s : R) (j : Bool) := side 1 (s*x/y) j

lemma Row.nz (h : Row x y s r) (j : Bool) : ratio (x:ℚ) (y:ℚ) (s:ℚ) j ≠ 0 := by
  have px := h.xp.ne'
  have py := h.yp
  have ps := h.sp
  cases j <;> simp [ratio,side,px,py,ps]

def pick (v : FinPlace ℚ) (r : ℕ) : Bool := decide (0 < ord v (↑(r^2:ℕ)))

lemma Row.gain (h : Row x y s r) (v : FinPlace ℚ) :
    ord v (↑(r^2:ℕ)) ≤ log (v.abv (ratio (x:ℚ) (y:ℚ) (s:ℚ) (pick v r))) := by
  unfold pick
  by_cases p : 0 < ord v (↑(r^2:ℕ))
  · have g := mark_order v (h.co.pow_left 2) h.dv (Int.natAbs_pos.mpr h.yp)
      (Nat.mul_pos (Int.natAbs_pos.mpr h.sp) h.xp) p
    rw [Nat.cast_mul,map_div₀,map_mul,abs_same,abs_same] at g
    rw [decide_eq_true p,ratio,side,map_div₀,map_mul]
    exact g
  simp only [decide_eq_false p,ratio,side,map_one,Real.log_one]
  exact le_of_not_gt p

#print axioms Row.rp
#print axioms abs_same
#print axioms Row.nz
#print axioms Row.gain
end
end SigmaSieve

/-! Only one payment per prime is required across all the samples and parameters. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

def charges [Fintype A] [Fintype I] (v : A → ℕ) (x r : I → ℕ) :=
  (∏ j, v j)*(∏ i, x i)*(∏ i, r i)

def points {R : Type} (v : A → R) (m : J → A) (x y : I → R) (c : I → Bool) :
    J ⊕ I → R := Sum.elim (v ∘ m) (fun i => side (x i) (y i) (c i))

def jac {R : Type} [Field R] [Fintype I] (x y s : I → R) (c : I → Bool) :=
  ∏ i, ratio (x i) (y i) (s i) (c i)

variable [Fintype A] [Fintype I] {v : A → ℕ} {X R : I → ℕ} {Y S : I → ℤ}

def opts (v : A → ℕ) (m : J → A) (X : I → ℕ) (Y : I → ℤ) :=
  points (fun j => (v j:ℚ)) m (fun i => (X i:ℚ)) (fun i => (Y i:ℚ))

def coeff (X : I → ℕ) (Y S : I → ℤ) :=
  jac (fun i => (X i:ℚ)) (fun i => (Y i:ℚ)) (fun i => (S i:ℚ))

lemma price (m : J → A) (w : FinPlace ℚ) :
    penalty w.place (opts v m X Y (pick w ∘ R)) ≤ fee (charges v X R:ℚ) w.place := by
  by_cases h : w.abv (charges v X R:ℚ)=1
  · apply le_trans _ (fee_nn ..)
    apply le_of_eq
    apply penalty_of_unit
    have u : w.abv (↑((∏ j, v j)*(∏ i, X i)):ℚ)=1 := unit_dvd w (dvd_mul_right ..) h
    rintro (j|i)
    · exact unit_dvd w ((Finset.dvd_prod_of_mem v (Finset.mem_univ (m j))).trans
        (dvd_mul_right ..)) u
    have f := unit_dvd w ((Finset.dvd_prod_of_mem R (Finset.mem_univ i)).trans
      (dvd_mul_left ..)) h
    have l : ord w (↑((R i)^2:ℕ))=0 := by
      rw [ord,Int.cast_natCast,Nat.cast_pow,map_pow,f,one_pow,Real.log_one,neg_zero]
    have p : pick w (R i)=false := decide_eq_false (not_lt_of_ge l.le)
    change w.abv (side (X i:ℚ) (Y i:ℚ) (pick w (R i)))=1
    rw [p,side]
    exact unit_dvd w ((Finset.dvd_prod_of_mem X (Finset.mem_univ i)).trans
      (dvd_mul_left ..)) u
  rw [fee_eq (v:=w.place) h]
  exact penalty_le ..

#print axioms price
end
end SigmaSieve

/-! Select derivative coordinates independently for each prime and each input, and compare their combined logarithmic gains. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

variable [Fintype A] [Fintype I] {v : A → ℕ} {X R : I → ℕ} {Y S : I → ℤ}
variable (g : ∀ i, Row (X i) (Y i) (S i) (R i)) (pv : ∀ j, 0 < v j)

include g in
lemma gain (p : FinPlace ℚ) :
    ord p (↑(∏ i, R i^2 : ℕ)) ≤ log (p.abv (coeff X Y S (pick p ∘ R))) := by
  unfold coeff jac
  rw [SigmaRank.ord_prod p (fun i => pow_pos (g i).rp 2),map_prod,Real.log_prod]
  · exact Finset.sum_le_sum (fun i _ => (g i).gain p)
  exact fun i _ => (p.abv.pos ((g i).nz _)).ne'

omit [Fintype A] [Fintype I] in
include g pv in
lemma ok (m : J → A) (c : I → Bool) (l : J ⊕ I) : opts v m X Y c l ≠ 0 := by
  cases l with
  | inl j => exact (show (v (m j):ℚ) ≠ 0 by exact_mod_cast (pv _).ne')
  | inr i =>
    change side (X i:ℚ) (Y i:ℚ) (c i) ≠ 0
    cases c i
    · exact (show (X i:ℚ) ≠ 0 by exact_mod_cast (g i).xp.ne')
    exact (show (Y i:ℚ) ≠ 0 by exact_mod_cast (g i).yp)

include g in
lemma options (v : A → ℕ) (m : J → A) (p : Place ℚ) :
    ∃ c, benefit (∏ i, R i^2) (charges v X R) 1 p ≤
      log (p.abv (coeff X Y S c)) - penalty p (opts v m X Y c) := by
  let w := ∏ i, R i^2
  cases p with
  | inf p =>
    refine ⟨fun _ => false,?_⟩
    have z : coeff X Y S (fun _ => false)=1 := by simp [coeff,jac,ratio,side]
    unfold benefit
    rw [arch_eq (by exact (show (Place.inf p).IsInf from rfl)),
      ← Int.cast_natCast (R:=ℚ) w,inf_log,Int.cast_natCast,sub_self,zero_add,z]
    exact sub_le_sub_left (le_trans (penalty_le ..) (fee_nn ..)) _
  | fin p =>
    refine ⟨pick p ∘ R,?_⟩
    unfold benefit
    rw [arch_eq_zero (by exact (show ¬(Place.fin p).IsInf from by intro h; cases h)),
      zero_sub,map_one,Real.log_one,add_zero,←Int.cast_natCast (R:=ℚ) w]
    exact sub_le_sub (gain g p) (price m p)

include g pv in
theorem lower [Fintype J] (m : J → A) (L : ℝ)
    (h : ∀ sel : Place ℚ → I → Bool, ∑ᶠ p : Place ℚ, p.weight *
       (log (p.abv (coeff X Y S (sel p))) - penalty p (opts v m X Y (sel p))) ≤ L) :
    log ((∏ i, R i^2:ℕ):ℝ) - log (rad (charges v X R):ℝ) ≤ L := by
  have pos : 0 < charges v X R :=
    Nat.mul_pos (Nat.mul_pos (Finset.prod_pos fun j _ => pv j) (Finset.prod_pos fun i _ => (g i).xp))
      (Finset.prod_pos fun i _ => (g i).rp)
  exact SigmaRank.select_bound _ _ (ok g pv m) pos (options g v m) L h

#print axioms gain
#print axioms ok
#print axioms options
#print axioms lower
end
end SigmaSieve

/-! Order the parameters before the samples. Each successive input avoids equations in its predecessors. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

open Set

def prior {E : Type} [One E] (a : A → E) (x : Fin k → E) (i : Fin k) : A ⊕ Fin k → E :=
  Sum.elim a (fun j => if j < i then x j else 1)

variable [Field K] [CharZero K] {a : A → K} {X : Fin k → K}

def earlier (a : A → K) (X : Fin k → K) (i : Fin k) :=
  dSpan ℚ (range (prior a X i))

lemma contains (i : Fin k) :
    dSpan ℚ (range a) ≤ earlier a X i := by
  apply Submodule.span_mono
  apply Set.image_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨.inl j,rfl⟩

lemma before_mem {i j : Fin k} (l : j < i) : dlog ℚ (X j) ∈ earlier a X i := by
  rw [earlier,←span_dlog_eq]
  apply Submodule.subset_span
  exact ⟨_,⟨.inr j,by simp [prior,l]⟩,rfl⟩

lemma independent [Fintype J] (w : J → Ω[K⁄ℚ])
    (li : LinearIndependent K w) (sp : Submodule.span K (range w)=dSpan ℚ (range a))
    (nx : ∀ i, X i ≠ 0) (ind : ∀ i, D ℚ K (X i) ∉ earlier a X i) :
    LinearIndependent K (Sum.elim w (dlog ℚ ∘ X)) := by
  let e := Fintype.equivFin J
  let t := Sum.elim (fun j => (e j).val) (fun i : Fin k => Fintype.card J+i.val)
  let L := Sum.elim (fun j => Submodule.span K (w '' {j}ᶜ)) (earlier a X)
  apply SigmaRank.by_time t _ _ L
  · rintro (j|i)
    · exact li.notMem_span j
    intro bad
    apply ind i
    have g : dlog ℚ (X i) ∈ earlier a X i := bad
    rw [dlog] at g
    exact ((earlier a X i).smul_mem_iff (inv_ne_zero (nx i))).mp g
  · rintro (i|i) (j|j) lt <;> simp only [t,Sum.elim_inl,Sum.elim_inr] at lt
    · exact Submodule.subset_span ⟨j,show j ∈ ({i}ᶜ:Set J) from
        fun h => lt.ne (by rw [show j=i from h]),rfl⟩
    · have := (e i).isLt
      omega
    · apply contains i
      rw [←sp]
      exact Submodule.subset_span (mem_range_self j)
    exact before_mem (by omega : j < i)
  rintro (i|i) (j|j) g <;> simp only [t,Sum.elim_inl,Sum.elim_inr] at g
  · exact congrArg Sum.inl (e.injective (Fin.ext g))
  · have := (e i).isLt
    omega
  · have := (e j).isLt
    omega
  exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel g))

#print axioms contains
#print axioms before_mem
#print axioms independent
end
end SigmaSieve

/-! Choose a basis with one logarithmic vector per independent input and a subset of the parameter vectors. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

open Set
variable [Field K] [CharZero K]

structure Axes (a : A → K) (X : Fin k → K) (m : J → A) (b : Basis (J ⊕ Fin k) K Ω[K⁄ℚ]) : Prop where
  param : ∀ j, b (.inl j)=dlog ℚ (a (m j))
  input : ∀ i, b (.inr i)=dlog ℚ (X i)
  span : Submodule.span K (range (b ∘ Sum.inl))=dSpan ℚ (range a)

theorem axes [Finite A] (a : A → K) (X : Fin k → K)
    (nx : ∀ i, X i ≠ 0) (ind : ∀ i, D ℚ K (X i) ∉ earlier a X i)
    (gen : IntermediateField.adjoin ℚ (insert 1 (range (Sum.elim a X)))=⊤) :
    ∃ (J : Type) (_ : Fintype J) (m : J → A) (b : Basis (J ⊕ Fin k) K Ω[K⁄ℚ]), Axes a X m b := by
  obtain ⟨J,m,inj,he,li⟩ := exists_linearIndependent' K (dlog ℚ ∘ a)
  let _ : Finite J := Finite.of_injective m inj
  let _ : Fintype J := Fintype.ofFinite J
  let w := (dlog ℚ ∘ a) ∘ m
  have sp : Submodule.span K (range w)=dSpan ℚ (range a) := by
    rw [show range w=range ((dlog ℚ ∘ a) ∘ m) from rfl,he,range_comp,span_dlog_eq]
  let v := Sum.elim w (dlog ℚ ∘ X)
  have full : dSpan ℚ (insert 1 (range (Sum.elim a X))) = ⊤ :=
    dSpan_eq_top.mpr (by rw [gen]; exact top_unique (IntermediateField.le_acl _))
  have all : ⊤ ≤ Submodule.span K (range v) := by
    rw [←full,←span_dlog_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,(rfl|⟨j|i,rfl⟩),rfl⟩
    · simp [dlog]
    · have l : Submodule.span K (range w) ≤ Submodule.span K (range v) := by
        apply Submodule.span_mono
        rintro _ ⟨j,rfl⟩
        exact ⟨.inl j,rfl⟩
      apply l
      rw [sp,←span_dlog_eq]
      exact Submodule.subset_span ⟨_,mem_range_self j,rfl⟩
    exact Submodule.subset_span ⟨.inr i,rfl⟩
  refine ⟨J,inferInstance,m,Basis.mk (independent w li sp nx ind) all,?_,?_,?_⟩
  · intro j; rw [Basis.mk_apply]; rfl
  · intro i; rw [Basis.mk_apply]; rfl
  rw [Basis.coe_mk]
  exact sp

#print axioms axes
end
end SigmaSieve

/-! Differentiate a moving integer polynomial while holding the parameters fixed. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

variable [Field K] [CharZero K] {a : A → K} {X : Fin k → K}
variable {m : J → A} {b : Basis (J ⊕ Fin k) K Ω[K⁄ℚ]}

def arg {R : Type} (a : A → R) (x : R) (l : Option A) := l.elim x a

def form (P : MvPolynomial (Option A) ℤ) (a : A → K) (x : K) :=
  MvPolynomial.aeval (arg a x) P

def diff (P : MvPolynomial (Option A) ℤ) := MvPolynomial.pderiv (none : Option A) P

lemma Axes.fixed (r : Axes a X m b) (i : Fin k) (j : A) :
    b.coord (.inr i) (D ℚ K (a j))=0 := by
  have l : dSpan ℚ (Set.range a) ≤ LinearMap.ker (b.coord (.inr i)) := by
    rw [←r.span]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    simp [Basis.coord_apply]
  apply LinearMap.mem_ker.mp
  apply l
  exact Submodule.subset_span ⟨_,Set.mem_range_self j,rfl⟩

lemma Axes.differentiate (r : Axes a X m b) (i j : Fin k) (P : MvPolynomial (Option A) ℤ) :
    b.coord (.inr i) (D ℚ K (form P a (X j))) =
      form (diff P) a (X j)*b.coord (.inr i) (D ℚ K (X j)) := by
  unfold diff form
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,map_add,hf,hg,add_mul]
  | mul_X f l hf =>
    simp only [map_add,map_mul (MvPolynomial.aeval (arg a (X j))),
      Derivation.leibniz,map_smul,hf,MvPolynomial.aeval_X]
    cases l with
    | none => simp [arg];ring
    | some h => simp [arg,r.fixed];ring

lemma Axes.log_axis (r : Axes a X m b) (i j : Fin k) (p : X j ≠ 0) :
    b.coord (.inr i) (D ℚ K (X j)) = X j * b.coord (.inr i) (b (.inr j)) := by
  rw [r.input,dlog,map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ p,one_mul]

#print axioms Axes.fixed
#print axioms Axes.differentiate
#print axioms Axes.log_axis
end
end SigmaSieve

/-! The logarithmic Jacobian has an identity block on the parameters and a diagonal block on the samples. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

variable [Field K] [CharZero K] {a : A → K} {X : Fin k → K}
variable {m : J → A} {b : Basis (J ⊕ Fin k) K Ω[K⁄ℚ]}

lemma Axes.factor (r : Axes a X m b) (nx : ∀ i, X i ≠ 0)
    (P : MvPolynomial (Option A) ℤ) (c : Fin k → Bool) (i j : Fin k) :
    b.coord (.inr i) (dlog ℚ (side (X j) (form P a (X j)) (c j))) =
      ratio (X j) (form P a (X j)) (form (diff P) a (X j)) (c j) *
        b.coord (.inr i) (b (.inr j)) := by
  cases c j
  · rw [side,ratio,side,one_mul,r.input]
  rw [side,ratio,side,dlog,map_smul,smul_eq_mul,r.differentiate,r.log_axis i j (nx j)]
  ring

variable [Fintype J] [DecidableEq J]

theorem Axes.det (r : Axes a X m b) (nx : ∀ i, X i ≠ 0)
    (P : MvPolynomial (Option A) ℤ) (c : Fin k → Bool) :
    b.det (fun j => dlog ℚ (points a m X (form P a ∘ X) c j)) =
      jac X (form P a ∘ X) (form (diff P) a ∘ X) c := by
  let v (j) := dlog ℚ (points a m X (form P a ∘ X) c j)
  let F (i) := ratio (X i) (form P a (X i)) (form (diff P) a (X i)) (c i)
  let T : Matrix J (Fin k) K := Matrix.of (fun j i => b.coord (.inl j) (v (.inr i)))
  have col (j) : v (.inl j)=b (.inl j) := (r.param j).symm
  have h : b.toMatrix v = Matrix.fromBlocks 1 T 0 (Matrix.diagonal F) := by
    ext (i|i) (j|j) : 1
    · by_cases h : i = j <;> simp [Basis.toMatrix_apply,col,h]
    · rfl
    · simp [Basis.toMatrix_apply,col]
    rw [Basis.toMatrix_apply,←Basis.coord_apply]
    change b.coord (.inr i) (dlog ℚ (side (X j) (form P a (X j)) (c j))) = Matrix.diagonal F i j
    rw [r.factor nx]
    by_cases e : i=j
    · subst i; simp [Basis.coord_apply,F]
    simp [Basis.coord_apply,e,Matrix.diagonal_apply_ne]
  change b.det v=∏ i, F i
  rw [Basis.det_apply,h,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_diagonal,one_mul]

#print axioms Axes.factor
#print axioms Axes.det
end
end SigmaSieve

/-! Transport evaluation and the two choices of sample coordinate to rational sequences. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

variable [Field K] [CharZero K] {φ : K →+* U u} {a : A → K} {x : I → K}
variable {v : ℕ → A → ℕ} {X : ℕ → I → ℕ}

def val (P : MvPolynomial (Option A) ℤ) (v : A → ℕ) (x : ℕ) : ℤ :=
  MvPolynomial.eval (arg (fun j => (v j:ℤ)) (x:ℤ)) P

lemma evaluate (ea : ∀ j, φ (a j)=Z u v j) (ex : ∀ j, φ (x j)=Z u X j)
    (P : MvPolynomial (Option A) ℤ) (j : I) :
    φ (form P a (x j)) = liftQ u (fun i => (val P (v i) (X i j):ℚ)) := by
  unfold form val
  induction P using MvPolynomial.induction_on with
  | C z =>
    simp only [MvPolynomial.aeval_C,MvPolynomial.eval_C]
    change φ (z:K)=liftQ u (z:ℕ → ℚ)
    rw [map_intCast,map_intCast]
  | add f g hf hg =>
    rw [map_add,map_add,hf,hg]
    simp only [map_add,Int.cast_add]
    rw [←map_add]
    rfl
  | mul_X f l hf =>
    rw [map_mul,map_mul,hf,MvPolynomial.aeval_X]
    simp only [map_mul,Int.cast_mul,MvPolynomial.eval_X]
    cases l with
    | none =>
      simp only [arg,Option.elim_none,ex,Z,N,Int.cast_natCast]
      rw [←map_mul]
      rfl
    | some d =>
      simp only [arg,Option.elim_some,ea,Z,N,Int.cast_natCast]
      rw [←map_mul]
      rfl

lemma coords (ea : ∀ j, φ (a j)=Z u v j) (ex : ∀ j, φ (x j)=Z u X j)
    (P : MvPolynomial (Option A) ℤ) (m : J → A) (c : I → Bool) (j : J ⊕ I) :
    φ (points a m x (form P a ∘ x) c j)=
      liftQ u (fun i => opts (v i) m (X i) (val P (v i) ∘ X i) c j) := by
  cases j with
  | inl j => exact ea (m j)
  | inr j =>
    simp only [opts,points,Sum.elim_inr,Function.comp_apply]
    cases c j
    · exact ex j
    exact evaluate ea ex P j

#print axioms evaluate
#print axioms coords
end
end SigmaSieve

/-! The product of logarithmic derivatives is represented by its value on each sampled integer tuple. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

variable [Field K] [CharZero K] {φ : K →+* U u} {a : A → K} {x : I → K}
variable {v : ℕ → A → ℕ} {X : ℕ → I → ℕ}

lemma slope (ea : ∀ j, φ (a j)=Z u v j) (ex : ∀ j, φ (x j)=Z u X j)
    (P : MvPolynomial (Option A) ℤ) (j : I) (c : Bool) :
    φ (ratio (x j) (form P a (x j)) (form (diff P) a (x j)) c)=
      liftQ u (fun i => ratio (X i j:ℚ) (val P (v i) (X i j):ℚ)
        (val (diff P) (v i) (X i j):ℚ) c) := by
  cases c
  · change φ 1=liftQ u 1
    simp
  change φ (form (diff P) a (x j)*x j/form P a (x j))=liftQ u
    ((fun i => (val (diff P) (v i) (X i j):ℚ))*(fun i => (X i j:ℚ)) /
      (fun i => (val P (v i) (X i j):ℚ)))
  simp only [map_div₀,map_mul,evaluate ea ex,ex,Z,N,liftQ,mk_div]

lemma volume [Fintype I] (ea : ∀ j, φ (a j)=Z u v j) (ex : ∀ j, φ (x j)=Z u X j)
    (P : MvPolynomial (Option A) ℤ) (c : I → Bool) :
    φ (jac x (form P a ∘ x) (form (diff P) a ∘ x) c)=
      liftQ u (fun i => coeff (X i) (val P (v i) ∘ X i) (val (diff P) (v i) ∘ X i) c) := by
  have e : (fun i => coeff (X i) (val P (v i) ∘ X i) (val (diff P) (v i) ∘ X i) c)=
      ∏ j, (fun i => ratio (X i j:ℚ) (val P (v i) (X i j):ℚ)
        (val (diff P) (v i) (X i j):ℚ) (c j)) := by
    funext i
    rw [Finset.prod_apply]
    rfl
  rw [jac,map_prod,e,map_prod]
  exact Finset.prod_congr rfl (fun j _ => slope ea ex P j (c j))

#print axioms slope
#print axioms volume
end
end SigmaSieve

/-! The relative Jacobian bound controls the aggregate cost of the large square divisors. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

variable [Fintype A] [Fintype J] [DecidableEq J]
variable [Field K] [CharZero K] {φ : K →+* U u} {a : A → K} {x : Fin k → K}
variable {v : ℕ → A → ℕ} {X R : ℕ → Fin k → ℕ}
variable {P : MvPolynomial (Option A) ℤ}

def gainLog (v : A → ℕ) (X R : Fin k → ℕ) : ℝ :=
  log ((∏ i, R i^2:ℕ):ℝ) - log (rad (charges v X R):ℝ)

theorem compare [Algebra.EssFiniteType ℚ K] {m : J → A} {b : Basis (J ⊕ Fin k) K Ω[K⁄ℚ]}
    (model : Model H φ) (basis : Axes a x m b)
    (g : ∀ i j, Row (X i j) (val P (v i) (X i j)) (val (diff P) (v i) (X i j)) (R i j))
    (pv : ∀ i j, 0 < v i j)
    (ea : ∀ j, φ (a j)=Z u v j) (ex : ∀ j, φ (x j)=Z u X j)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in u, gainLog (v i) (X i) (R i) ≤ charge ℚ ℚ + ε*H i := by
  let f := points a m x (form P a ∘ x)
  let W := jac x (form P a ∘ x) (form (diff P) a ∘ x)
  have nx (j) : x j ≠ 0 := SigmaRank.nonzero (q:=fun i => (X i j:ℚ)) (ex j)
    (fun i => by exact_mod_cast (g i j).xp.ne')
  have hf (c j) : f c j ≠ 0 := by
    apply SigmaRank.nonzero (coords ea ex P m c j)
    exact fun i => ok (g i) (pv i) m c j
  have hj (c) : W c ≠ 0 := by
    apply SigmaRank.nonzero (volume ea ex P c)
    intro i
    unfold coeff jac
    simp only [Function.comp_apply]
    apply Finset.prod_ne_zero_iff.mpr
    exact fun j _ => (g i j).nz (c j)
  have ht := fun z => mem_bddHeight.mp (model.ht z)
  have hd : ∃ l : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ l := ⟨_,fun _ => le_rfl⟩
  have bound := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd model.lim (cheap_Q model.lim) ht b f hf W
    (fun c => (basis.det nx P c).symm) hj he
  have ev : ∀ᶠ i in u, ∀ c, coeff (X i) (val P (v i) ∘ X i) (val (diff P) (v i) ∘ X i) c =
      (φ (W c)).rep i := eventually_all.mpr fun c => mk_eq_iff.mp (volume ea ex P c).symm
  have ef : ∀ᶠ i in u, ∀ c j, opts (v i) m (X i) (val P (v i) ∘ X i) c j=
      (φ (f c j)).rep i :=
    eventually_all.mpr fun c => eventually_all.mpr fun j =>
      mk_eq_iff.mp (coords ea ex P m c j).symm
  filter_upwards [ev,ef,bound] with i aj ax h
  apply lower (g i) (pv i) m
  intro sel
  simpa only [←aj,←ax,Function.comp_def] using h sel

#print axioms compare
end
end SigmaSieve

/-! Successive avoidance produces a model with free input differentials. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

variable {v : ℕ → A → ℕ} {X R : ℕ → Fin k → ℕ} {U₀ : ℕ → ℕ}
variable {P : MvPolynomial (Option A) ℤ}

lemma moderate (hl : Tendsto (fun i => log (U₀ i:ℝ)) u atTop) {z : ℕ → ℕ}
    (p : ∀ i, 0 < z i) (b : ∀ i, z i ≤ U₀ i ^ m) :
    N u z ∈ small hl := by
  apply mk_mem_bddHeight.mpr
  refine ⟨(m:ℝ),.of_forall fun i => ?_⟩
  rw [log_nat (p i).ne',←Real.log_pow,←Nat.cast_pow]
  exact log_le_nat (p i) (b i)

lemma project [Field K] [CharZero K] {φ : K →+* U u} {a : A → K} {x : Fin k → K}
    (ea : ∀ j, φ (a j)=Z u v j) (ex : ∀ j, φ (x j)=Z u X j)
    (i : Fin k) (j : A ⊕ Fin k) :
    φ (prior a x i j)=Z u (fun t => prior (v t) (X t) i) j := by
  cases j with
  | inl j => exact ea j
  | inr j =>
    by_cases h : j < i
    · simpa only [prior,Sum.elim_inr,h,ite_true,Z] using ex j
    simp only [prior,Sum.elim_inr,h,ite_false,Z,N,Nat.cast_one]
    change φ 1=liftQ u 1
    simp

theorem tiny [Fintype A] (hl : Tendsto (fun i => log (U₀ i:ℝ)) u atTop)
    (pv : ∀ i j, 0 < v i j) (bv : ∀ i j, v i j ≤ U₀ i^m)
    (bx : ∀ i j, X i j ≤ U₀ i^m)
    (g : ∀ i j, Row (X i j) (val P (v i) (X i j)) (val (diff P) (v i) (X i j)) (R i j))
    (avoid : ∀ j, ∀ Q : Family (A ⊕ Fin k), ∀ᶠ i in u,
      ¬cuts Q (X i j:ℚ) (fun l => (prior (E:=ℕ) (v i) (X i) j l:ℚ))) :
    Tiny u (fun i => log (U₀ i:ℝ)) (fun i => gainLog (v i) (X i) (R i)) := by
  let W i := Sum.elim (v i) (X i)
  have smallW (j) : Z u W j ∈ small hl := by
    cases j with
    | inl j => exact moderate hl (z:=fun i => v i j) (fun i => pv i j) (fun i => bv i j)
    | inr j => exact moderate hl (z:=fun i => X i j) (fun i => (g i j).xp) (fun i => bx i j)
  obtain ⟨K,_,_,_,φ,z,w,hz,hw,M,gen⟩ := makeModel hl 1 (Z u W) (one_mem _) smallW
  let a j := w (.inl j)
  let x j := w (.inr j)
  have ea (j) : φ (a j)=Z u v j := hw (.inl j)
  have ex (j) : φ (x j)=Z u X j := hw (.inr j)
  have nx (j) : x j ≠ 0 := (map_ne_zero φ).mp ((ex j).symm ▸
    N_ne u (y:=fun i => X i j) (fun i => (g i j).xp))
  have ind (j) : D ℚ K (x j) ∉ earlier a x j :=
    independent_input φ (x j) (prior a x j) (fun i => X i j)
      (fun i => prior (v i) (X i) j) (ex j) (project ea ex j) (avoid j)
  have zh : z=1 := φ.injective (hz.trans (map_one φ).symm)
  have wh : w=Sum.elim a x := funext fun j => by cases j <;> rfl
  rw [zh,wh] at gen
  obtain ⟨J,fi,idx,b,r⟩ := axes a x nx ind gen
  intro ε he
  have h : 0 < ε/2 := by positivity
  have hcmp := compare M r g pv ea ex h
  filter_upwards [hcmp,(Tiny.const hl (charge ℚ ℚ)) _ h] with i hv hi
  linarith

#print axioms moderate
#print axioms project
#print axioms tiny
end
end SigmaSieve

/-! One more input than the exponent budget of the parameters forces a strictly positive logarithmic surplus. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

variable [Fintype A] {v : A → ℕ} {X R : Fin k → ℕ}
variable {P : MvPolynomial (Option A) ℤ}

lemma budget (hk : k=m*Fintype.card A+1) (hv : ∀ j, v j ≤ B^m)
    (h : ∀ i, B*X i ≤ R i) :
    B*(∏ j, v j)*(∏ i, X i) ≤ ∏ i, R i := by
  have t : (∏ j, v j) ≤ (B^m)^Fintype.card A := by
    simpa using Finset.prod_le_prod (s:=Finset.univ) (g:=fun _ => B^m) (fun j _ => hv j)
  have f : B*(∏ j, v j) ≤ B^k := by
    rw [hk,pow_succ',pow_mul]
    exact Nat.mul_le_mul_left _ t
  apply (Nat.mul_le_mul_right _ f).trans
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (Finset.prod_le_prod (s:=Finset.univ) (fun i _ => h i))

lemma large (hk : k=m*Fintype.card A+1) (bp : 0 < B)
    (pv : ∀ j, 0 < v j) (hv : ∀ j, v j ≤ B^m)
    (g : ∀ i, Row (X i) (val P v (X i)) (val (diff P) v (X i)) (R i))
    (h : ∀ i, B*X i ≤ R i) :
    log (B:ℝ) ≤ gainLog v X R := by
  have p : 0 < charges v X R :=
    Nat.mul_pos (Nat.mul_pos (Finset.prod_pos fun j _ => pv j) (Finset.prod_pos fun i _ => (g i).xp))
      (Finset.prod_pos fun i _ => (g i).rp)
  have rp : 0 < rad (charges v X R) := Nat.radical_pos _
  have l : B*rad (charges v X R) ≤ ∏ i, R i^2 := by
    apply (Nat.mul_le_mul_left B (Nat.le_of_dvd p UniqueFactorizationMonoid.radical_dvd_self)).trans
    rw [charges,←mul_assoc,←mul_assoc,Finset.prod_pow,pow_two]
    exact Nat.mul_le_mul_right _ (budget hk hv h)
  have e := log_le_nat (Nat.mul_pos bp rp) l
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at e
  exact le_sub_iff_add_le.mpr e

#print axioms budget
#print axioms large
end
end SigmaSieve

/-! Greedy selection outside bounded-degree specializations involving the parameters and earlier inputs. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

variable {T : Finset ℕ}

def weight (E : Finset (Family A)) := ∑ Q ∈ E, Q.natDegree

lemma pick_input (E : Finset (Family A)) (h : weight E < T.card) (v : A → ℕ) :
    ∃ x ∈ T, ¬hit E x v := by
  let roots (Q : Family A) := (specialize Q (fun j => (v j:ℚ))).roots.toFinset
  have l (Q) : (roots Q).card ≤ Q.natDegree :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  have b : (E.biUnion roots).card < (T.image (Nat.cast : ℕ → ℚ)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective]
    exact lt_of_le_of_lt (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun Q _ => l Q)) h
  obtain ⟨_,hx₀,no⟩ := Finset.exists_mem_notMem_of_card_lt_card b
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hx₀
  refine ⟨x,hx,?_⟩
  rintro ⟨Q,hQ,nz,r⟩
  exact no (Finset.mem_biUnion.mpr ⟨Q,hQ,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr r)⟩)

lemma stable (v : A → ℕ) (X : Fin k → ℕ) {i j : Fin k} (h : i ≤ j) (x : ℕ) :
    prior v (Function.update X j x) i=prior v X i := by
  funext l
  cases l with
  | inl => rfl
  | inr l =>
    by_cases hl : l < i
    · simp only [prior,Sum.elim_inr,hl,ite_true,Function.update_of_ne (hl.trans_le h).ne]
    simp [prior,hl]

lemma select (v : A → ℕ) (E : Finset (Family (A ⊕ Fin k))) (h : weight E < T.card) :
    ∃ X : Fin k → ℕ, ∀ j, X j ∈ T ∧ ¬hit E (X j) (prior v X j) := by
  suffices aux : ∀ n ≤ k, ∃ X : Fin k → ℕ, ∀ j : Fin k, j.val < n →
      X j ∈ T ∧ ¬hit E (X j) (prior v X j) by
    obtain ⟨X,H⟩ := aux k le_rfl
    exact ⟨X,fun j => H j j.isLt⟩
  intro n
  induction n with
  | zero => exact fun _ => ⟨fun _ => 1,fun j h => False.elim (Nat.not_lt_zero j.val h)⟩
  | succ l ih =>
    intro hl
    obtain ⟨X,H⟩ := ih (Nat.le_of_succ_le hl)
    let j : Fin k := ⟨l,hl⟩
    obtain ⟨x,p,nx⟩ := pick_input E h (prior v X j)
    refine ⟨Function.update X j x,?_⟩
    intro i hi
    have le : i ≤ j := Nat.le_of_lt_succ hi
    rw [stable v X le]
    rcases le.eq_or_lt with e|lt
    · subst i
      rw [Function.update_self]
      exact ⟨p,nx⟩
    rw [Function.update_of_ne lt.ne]
    exact H i lt

#print axioms pick_input
#print axioms stable
#print axioms select
end
end SigmaSieve

/-! A uniform constant bound for marked inputs, even when the parameters of the polynomial are moving. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

variable [Fintype A]

def marked (P : MvPolynomial (Option A) ℤ) (v : A → ℕ) (B x : ℕ) : Prop :=
  ∃ r, Row x (val P v x) (val (diff P) v x) r ∧ B*x ≤ r

theorem short (P : MvPolynomial (Option A) ℤ) (m : ℕ) :
    ∃ D C : ℕ, ∀ B ≥ D, ∀ v : A → ℕ, (∀ j, 0 < v j) → (∀ j, v j ≤ B^m) →
      ∀ T : Finset ℕ, (∀ x ∈ T, x ≤ B^m ∧ marked P v B x) → T.card ≤ C := by
  let k := m*Fintype.card A+1
  obtain ⟨f,hf⟩ := enumerate (A ⊕ Fin k)
  let E i := (Finset.range (i+1)).image f
  by_contra! fail
  choose U₀ hi v pv bv T g big using fun i : ℕ => fail (i+1) (weight (E i))
  choose X hx using fun i => select (v i) (E i) (big i)
  have data (i) (j) := g i (X i j) (hx i j).1
  choose R rows r using fun i j => (data i j).2
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have tM : Tendsto U₀ u atTop := tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hi i)) tl
  have hl : Tendsto (fun i => log (U₀ i:ℝ)) u atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tM)
  have avoid (j) (Q : Family (A ⊕ Fin k)) : ∀ᶠ i in u,
      ¬cuts Q (X i j:ℚ) (fun l => (prior (E:=ℕ) (v i) (X i) j l:ℚ)) := by
    obtain ⟨l,rfl⟩ := hf Q
    filter_upwards [tl.eventually (eventually_ge_atTop l)] with i li w
    exact (hx i j).2 ⟨f l,Finset.mem_image_of_mem _ (Finset.mem_range.mpr
      (Nat.lt_succ_of_le li)),w⟩
  have small := tiny hl pv bv (fun i j => (data i j).1) rows avoid
  obtain ⟨i,li,lp⟩ := ((small (1/2) (by norm_num)).and (hl.eventually (eventually_gt_atTop 0))).exists
  have high := large (k:=k) rfl (show 0 < U₀ i by have := hi i; omega)
    (pv i) (bv i) (rows i) (r i)
  linarith

#print axioms short
end
end SigmaSieve

/-! Translate by a variable origin before counting. The derivative commutes with this change of variables. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

open MvPolynomial

def translatedVars (l : Option A) : MvPolynomial (Option (Option A)) ℤ :=
  l.elim (X none + X (some none)) (fun j => X (some (some j)))

def translate (P : MvPolynomial (Option A) ℤ) :=
  MvPolynomial.bind₁ translatedVars P

def basePt (v : A → ℕ) (j : ℕ) := arg v j

lemma translate_val (P : MvPolynomial (Option A) ℤ) (v : A → ℕ) (j x : ℕ) :
    val (translate P) (basePt v j) x = val P v (x+j) := by
  unfold translate val
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f l hf =>
    simp only [map_mul,hf]
    cases l <;> simp [translatedVars,arg,basePt]

lemma translate_diff (P : MvPolynomial (Option A) ℤ) :
    diff (translate P)=translate (diff P) := by
  unfold translate diff
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f l hf =>
    simp only [map_mul (MvPolynomial.bind₁ translatedVars),Derivation.leibniz,hf,
      smul_eq_mul,map_add]
    cases l <;> simp [translatedVars]

#print axioms translate_val
#print axioms translate_diff
end
end SigmaSieve

/-! The simple root condition is preserved after translation to a shorter window. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

open Finset

variable {N h j i L : ℕ} {P : MvPolynomial (Option A) ℤ} {v : A → ℕ}

def simple (P : MvPolynomial (Option A) ℤ) (v : A → ℕ) (N i : ℕ) : Prop :=
  val P v i ≠ 0 ∧ ∃ r : ℕ, r.Prime ∧ N < r ∧ r^2 ∣ (val P v i).natAbs ∧
    ¬r ∣ (val (diff P) v i).natAbs

lemma shifted (u : simple P v N i) (p : 0 < B) (l : j < i) (b : B*(i-j) ≤ N) :
    marked (translate P) (basePt v j) B (i-j) := by
  obtain ⟨nz,r,pr,gr,d,c⟩ := u
  refine ⟨r,?_,(b.trans gr.le)⟩
  rw [translate_diff,translate_val,translate_val,Nat.sub_add_cancel l.le]
  have pos := Nat.sub_pos_of_lt l
  have lt : i-j < r := (Nat.le_mul_of_pos_left _ p).trans_lt (b.trans_lt gr)
  have sp : val (diff P) v i ≠ 0 := fun z => c (by rw [z,Int.natAbs_zero];exact dvd_zero _)
  exact ⟨pos,nz,sp,d, (pr.coprime_iff_not_dvd.mpr c).mul_right
    (pr.coprime_iff_not_dvd.mpr (fun dv => lt.not_ge (Nat.le_of_dvd pos dv)))⟩

lemma width {t : ℕ} (l : t ≤ j)
    (h : B*(i-t)/(N+1)=B*(j-t)/(N+1)) : B*(i-j) ≤ N := by
  have v := Nat.lt_mul_div_succ (B*(i-t)) (Nat.succ_pos N)
  rw [Nat.succ_eq_add_one,h,mul_add,mul_one] at v
  have w := Nat.mul_div_le (B*(j-t)) (N+1)
  rw [show i-j=i-t-(j-t) by omega,Nat.mul_sub]
  omega

#print axioms shifted
#print axioms width
end
end SigmaSieve

/-! On each short interval the translated polynomial has a bounded number of marked samples. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

open Finset
variable [Fintype A]
variable {P : MvPolynomial (Option A) ℤ} {v : A → ℕ} {N t h L : ℕ}

theorem buckets (P : MvPolynomial (Option A) ℤ) (m : ℕ) :
    ∃ D C : ℕ, ∀ B ≥ D, ∀ N t : ℕ, ∀ v : A → ℕ, (∀ j, 0 < v j) → (∀ j, v j ≤ B^m) →
      ∀ T : Finset ℕ, (∀ i ∈ T, t ≤ i ∧ i ≤ t+N ∧ 0 < i ∧ i ≤ B^m ∧ simple P v N i) →
      T.card ≤ C*B := by
  obtain ⟨D,C,e⟩ := short (translate P) m
  refine ⟨D+1,C+1,?_⟩
  intro B hb N t v pv bv T h
  have maps (i) (hi : i ∈ T) : B*(i-t)/(N+1) ∈ range B := by
    rw [mem_range,Nat.div_lt_iff_lt_mul (Nat.succ_pos N)]
    have l := (h i hi).2.1
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  apply le_trans (card_le_mul_card_image_of_maps_to maps (C+1) ?_) (by rw [card_range])
  intro b _
  let S := T.filter (fun i => B*(i-t)/(N+1)=b)
  change S.card ≤ C+1
  rcases S.eq_empty_or_nonempty with l|l
  · simp [l]
  let j := S.min' l
  have lj : j ∈ S := S.min'_mem l
  obtain ⟨tj,ej⟩ := mem_filter.mp lj
  obtain ⟨aj,_,pj,cj,_⟩ := h j tj
  rw [←card_erase_add_one lj]
  apply Nat.add_le_add_right
  have left (i) (hi : i ∈ S.erase j) : j < i := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    exact (min'_le S i mem).lt_of_ne ne.symm
  have inj : Set.InjOn (fun i : ℕ => i-j) (S.erase j : Set ℕ) := by
    intro i hi l hl eq
    have ih := left i hi
    have lh := left l hl
    dsimp at eq
    omega
  rw [←card_image_iff.mpr inj]
  apply e B (by omega) (basePt v j)
  · rintro (_|k)
    · exact pj
    exact pv k
  · rintro (_|k)
    · exact cj
    exact bv k
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨ti,ei⟩ := mem_filter.mp (mem_erase.mp hi).2
  obtain ⟨_,_,_,ci,si⟩ := h i ti
  exact ⟨(Nat.sub_le i j).trans ci,shifted si (by omega) (left i hi) (width aj (ei.trans ej.symm))⟩

#print axioms buckets
end
end SigmaSieve

/-! Arbitrary fixed polynomial families with polynomially growing parameters have subpower bounds on every interval of length N. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

open Finset
variable [Fintype A]
variable {P : MvPolynomial (Option A) ℤ} {v : A → ℕ} {N t h L : ℕ}

theorem sieve (P : MvPolynomial (Option A) ℤ) (m h : ℕ) (ph : 0 < h) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ v : A → ℕ, (∀ j, 0 < v j) → (∀ j, v j ≤ N^m) →
      ∀ t : ℕ, ∀ T : Finset ℕ, (∀ i ∈ T, t ≤ i ∧ i ≤ t+N ∧ 0 < i ∧ i ≤ N^m ∧ simple P v N i) →
      T.card^h ≤ N := by
  let d := 2*h
  have pd : 0 < d := by unfold d; omega
  obtain ⟨D,C,e⟩ := buckets P (2*d*m)
  refine ⟨(D+C+2)^d,?_⟩
  intro N l v pv bv t T g
  let B := d.nthRoot N
  have a : D+C+2 ≤ B := (Nat.le_nthRoot_iff pd.ne').mpr l
  have r : B^d ≤ N := Nat.pow_nthRoot_le (Or.inl pd.ne')
  have b : B+1 ≤ B^2 := by nlinarith
  have w : N ≤ B^(2*d) := by
    rw [pow_mul]
    exact (Nat.lt_pow_nthRoot_add_one pd.ne' N).le.trans (Nat.pow_le_pow_left b _)
  have z : N^m ≤ B^(2*d*m) := by rw [pow_mul]; exact Nat.pow_le_pow_left w m
  have hT : T.card ≤ C*B := by
    apply e B (by omega) N t v pv (fun j => (bv j).trans z)
    intro i hi
    obtain ⟨p,q,y,s,f⟩ := g i hi
    exact ⟨p,q,y,s.trans z,f⟩
  have cB : C ≤ B := by omega
  apply le_trans _ r
  unfold d
  rw [pow_mul,sq]
  exact Nat.pow_le_pow_left (hT.trans (Nat.mul_le_mul_right B cB)) h

#print axioms sieve
end
end SigmaSieve


/-! For a fixed multiplier the next state is quadratic in the squared prime. For a fixed squared prime it is linear in the multiplier. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

open MvPolynomial
open SigmaThreeMin (Step phi disc)
variable {N q a r b t u w M l : ℕ}

def quad : MvPolynomial (Option Unit) ℤ :=
  (X (some ()) + 1)*(X none ^ 2 + X none + 1)-1

def lin : MvPolynomial (Option Unit) ℤ :=
  (X none + 1)*(X (some ()) ^ 2 + X (some ()) + 1)-1

lemma quadratic (h : Step N q a r b) :
    val quad (fun _ => a) q=(↑(b*r^2):ℤ) ∧
    val (diff quad) (fun _ => a) q=(↑((a+1)*(2*q+1)):ℤ) := by
  constructor
  · have e := h.cast
    unfold phi at e
    simp [val,quad,arg]
    push_cast at e
    linarith only [e]
  simp [val,diff,quad,arg]

lemma linear (h : Step N q a r b) :
    val lin (fun _ => q) a=(↑(b*r^2):ℤ) ∧
    val (diff lin) (fun _ => q) a=(↑(phi q):ℤ) := by
  constructor
  · have e := h.cast
    unfold phi at e
    simp [val,lin,arg]
    push_cast at e
    linarith only [e]
  simp [val,lin,diff,phi,arg]

lemma criterion {x c s : ℕ} {P : MvPolynomial (Option Unit) ℤ} (p : Step N q a r b)
    (e : val P (fun _ => c) x=(↑(b*r^2):ℤ) ∧ val (diff P) (fun _ => c) x=(s:ℤ))
    (l : M < r) (u : r.Coprime s) : simple P (fun _ => c) M x := by
  unfold simple
  rw [e.1,e.2,Int.natAbs_natCast,Int.natAbs_natCast]
  have nz := Nat.mul_pos p.dst.ap.pos (pow_pos p.dst.qp.pos 2)
  exact ⟨by positivity,r,p.dst.qp,l,Nat.dvd_mul_left _ _,p.dst.qp.coprime_iff_not_dvd.mp u⟩

#print axioms quadratic
#print axioms linear
#print axioms criterion
end
end SigmaSieve

/-! There is at most one exceptional input per interval in a quintic box, even when the multiplier is larger than the squared prime. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

open MvPolynomial
open SigmaThreeMin (Step phi disc)
variable {N q a r b t u w M l : ℕ}

lemma simple_lin (h : Step N q a r b) (l : M < r) :
    simple lin (fun _ => q) M a :=
  criterion h (linear h) l h.unit_b.2.symm

lemma critical (h : Step N q a r b) (l : M < r)
    (no : ¬simple quad (fun _ => a) M q) :
    r ∣ 2*q+1 ∧ r^2 ∣ disc a := by
  have d : r ∣ 2*q+1 := by
    by_contra nd
    apply no
    exact criterion h (quadratic h) l
      ((h.square_unit.of_dvd_left (dvd_pow_self _ (by decide : 2≠0))).mul_right
        (h.dst.qp.coprime_iff_not_dvd.mpr nd))
  have z : r^2 ∣ (a+1)*(2*q+1)^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd d 2) _
  refine ⟨d,?_⟩
  rw [←Nat.dvd_add_right z,h.conic]
  exact Nat.dvd_mul_left _ _

lemma exceptional {q' r' b' : ℕ} (n : 3 < N)
    (h : Step N q a r b) (l : M < r) (no : ¬simple quad (fun _ => a) M q)
    (h' : Step N q' a r' b') (l' : M < r') (no' : ¬simple quad (fun _ => a) M q')
    (le : q ≤ q') (d : q' ≤ q+M) : q=q' := by
  obtain ⟨u,v⟩ := critical h l no
  obtain ⟨u',v'⟩ := critical h' l' no'
  have eq : r=r' := by
    by_contra ne
    have co := (Nat.coprime_primes h.dst.qp h'.dst.qp).mpr ne
    have ub := Nat.le_of_dvd (SigmaThreeMin.good_disc h.src.ap.pos).1
      ((co.pow_left 2 |>.pow_right 2).mul_dvd_of_dvd_of_dvd v v')
    have low : N^2*N^2 ≤ r^2*r'^2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h.dst.lq.le _) (Nat.pow_le_pow_left h'.dst.lq.le _)
    have hi := h.src.other
    unfold disc at ub
    nlinarith [low.trans (ub.trans (Nat.sub_le _ _)),Nat.mul_lt_mul_of_pos_right n (show 0 < N^3 by positivity)]
  subst r'
  have diff : r ∣ 2*(q'-q) := by
    rw [Nat.mul_sub,←Nat.add_sub_add_right (2*q') 1 (2*q)]
    exact Nat.dvd_sub u' u
  have co := h.dst.qp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by have := h.dst.lq; omega))
  have dvd := co.dvd_of_dvd_mul_left diff
  by_contra neq
  exact (show q'-q < r by omega).not_ge (Nat.le_of_dvd (by omega) dvd)

#print axioms simple_lin
#print axioms critical
#print axioms exceptional
end
end SigmaSieve

/-! The linear and quadratic alternatives give subpower bounds for either choice of a prescribed prime. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

open Finset
open SigmaThreeMin (Step)
variable {N q a r b t w z M l h C : ℕ} {T : Finset ℕ}

def Next (N M q a : ℕ) : Prop := ∃ r b : ℕ, Step N q a r b ∧ M < r

lemma dimensions (e : Next N M q a) (hm : N ≤ M) :
    0 < q ∧ q ≤ M^3 ∧ 0 < a ∧ a ≤ M^3 := by
  obtain ⟨r,b,p,_⟩ := e
  exact ⟨p.src.qp.pos,p.src.base.trans ((Nat.pow_le_pow_right p.src.scale
    (by decide : 2 ≤ 3)).trans (Nat.pow_le_pow_left hm _)),p.src.ap.pos,
    p.src.other.trans (Nat.pow_le_pow_left hm _)⟩

lemma two_parts {x y : ℕ} (hx : x^(2*h) ≤ M) (hy : y^(2*h) ≤ M)
    (m : 2^(2*h) ≤ M) : (x+y)^h ≤ M := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,mul_comm h]
  apply le_trans (Nat.pow_le_pow_left (show x+y ≤ 2*max x y by omega) (2*h))
  rw [mul_pow,pow_two]
  have hi : max x y^(2*h) ≤ M := by
    rcases le_total x y with l|l
    · rw [max_eq_right l];exact hy
    rw [max_eq_left l];exact hx
  exact Nat.mul_le_mul m hi

theorem fibres (h : ℕ) (ph : 0 < h) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ M ≥ N, ∀ t z : ℕ, ∀ T : Finset ℕ,
      ((∀ i ∈ T, t ≤ i ∧ i ≤ t+M ∧ Next N M i z) ∨
       (∀ i ∈ T, t ≤ i ∧ i ≤ t+M ∧ Next N M z i)) → T.card^h ≤ M := by
  obtain ⟨D,d⟩ := sieve quad 3 (2*h) (by positivity)
  obtain ⟨E,e⟩ := sieve lin 3 h ph
  refine ⟨D+E+2^(2*h)+4,?_⟩
  intro N hN M hm t z T g
  have ph₂ : 0 < (2:ℕ)^(2*h) := by positivity
  have lo : 3 < N := by omega
  have mo : 1 ≤ M := by omega
  rcases T.eq_empty_or_nonempty with l|⟨x,hx⟩
  · rw [l,card_empty,Nat.zero_pow ph]
    exact Nat.zero_le _
  rcases g with g|g
  · have b := dimensions (g x hx).2.2 hm
    let good i := simple quad (fun _ => z) M i
    have b₁ : (T.filter good).card^(2*h) ≤ M := by
      apply d M (by omega) (fun _ => z) (fun _ => b.2.2.1) (fun _ => b.2.2.2) t
      intro i hi
      obtain ⟨m,s⟩ := mem_filter.mp hi
      obtain ⟨l,r,p⟩ := g i m
      have v := dimensions p hm
      exact ⟨l,r,v.1,v.2.1,s⟩
    have b₂ : (T.filter (fun i => ¬good i)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨it,io⟩ := mem_filter.mp hi
      obtain ⟨jt,jo⟩ := mem_filter.mp hj
      obtain ⟨li,ri,r,b',s,k⟩ := g i it
      obtain ⟨lj,rj,r',b'',s',k'⟩ := g j jt
      rcases le_total i j with le|le
      · exact exceptional lo s k io s' k' jo le (by omega)
      exact (exceptional lo s' k' jo s k io le (by omega)).symm
    rw [←card_filter_add_card_filter_not good]
    apply two_parts b₁ _ (by omega)
    exact (Nat.pow_le_pow_left b₂ _).trans (by rw [one_pow];exact mo)
  have b := dimensions (g x hx).2.2 hm
  apply e M (show E ≤ M by omega) (fun _ => z) (fun _ => b.1) (fun _ => b.2.1) t
  intro i hi
  obtain ⟨l,r,p⟩ := g i hi
  have v := dimensions p hm
  obtain ⟨r',b',s,k⟩ := p
  exact ⟨l,r,v.2.2.1,v.2.2.2,simple_lin s k⟩

#print axioms dimensions
#print axioms two_parts
#print axioms fibres
end
end SigmaSieve

/-! Prescribe just the smaller prime and an interval for the other one. Its position as base or multiplier need not be known. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

open Finset
open SigmaThreeMin (Step)
variable {N q a r b t w z M l h C : ℕ} {T : Finset ℕ}

def Edge (N M : ℕ) (x : ℕ × ℕ) := Next N M x.1 x.2
def lo (x : ℕ × ℕ) := min x.1 x.2
def hi (x : ℕ × ℕ) := max x.1 x.2

theorem minimum (h : ℕ) (ph : 0 < h) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ M ≥ N, ∀ t z : ℕ, ∀ S : Finset (ℕ × ℕ),
      (∀ x ∈ S, Edge N M x ∧ lo x=z ∧ t ≤ hi x ∧ hi x ≤ t+M) → S.card^h ≤ M := by
  obtain ⟨D,d⟩ := fibres (2*h) (by positivity)
  refine ⟨D+2^(2*h),?_⟩
  intro N l M hm t z S g
  have p : 0 < (2:ℕ)^(2*h) := by positivity
  have f := d N (by omega) M hm t z
  let U := S.filter (fun x => x.1 ≤ x.2)
  let V := S.filter (fun x => ¬x.1 ≤ x.2)
  have hu (x) (hx : x ∈ U) : x.1=z ∧ t ≤ x.2 ∧ x.2 ≤ t+M ∧ Next N M z x.2 := by
    obtain ⟨m,e⟩ := mem_filter.mp hx
    obtain ⟨s,eq,l,r⟩ := g x m
    rw [lo,min_eq_left e] at eq
    rw [hi,max_eq_right e] at l r
    exact ⟨eq,l,r,by rw [←eq]; exact s⟩
  have hv (x) (hx : x ∈ V) : x.2=z ∧ t ≤ x.1 ∧ x.1 ≤ t+M ∧ Next N M x.1 z := by
    obtain ⟨m,e⟩ := mem_filter.mp hx
    obtain ⟨s,eq,l,r⟩ := g x m
    rw [lo,min_eq_right (le_of_not_ge e)] at eq
    rw [hi,max_eq_left (le_of_not_ge e)] at l r
    exact ⟨eq,l,r,by rw [←eq]; exact s⟩
  have iu : Set.InjOn Prod.snd (U : Set (ℕ × ℕ)) :=
    fun x hx y hy eq => Prod.ext ((hu x hx).1.trans (hu y hy).1.symm) eq
  have iv : Set.InjOn Prod.fst (V : Set (ℕ × ℕ)) :=
    fun x hx y hy eq => Prod.ext eq ((hv x hx).1.trans (hv y hy).1.symm)
  rw [←card_filter_add_card_filter_not (fun x : ℕ × ℕ => x.1 ≤ x.2)]
  change (U.card+V.card)^h ≤ M
  apply two_parts _ _ (by omega)
  · rw [←card_image_iff.mpr iu]
    apply f
    right
    intro i hi
    obtain ⟨x,m,rfl⟩ := mem_image.mp hi
    exact (hu x m).2
  rw [←card_image_iff.mpr iv]
  apply f
  left
  intro i hi
  obtain ⟨x,m,rfl⟩ := mem_image.mp hi
  exact (hv x m).2

#print axioms minimum
end
end SigmaSieve

/-! A dyadic partition by the unknown prime uses only a subpower number of windows. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

open Finset
open SigmaThreeMin (Step)
variable {N q a r b t w z M l h C : ℕ} {T : Finset ℕ}

def level (N r : ℕ) := Nat.log 2 ((r-1)/N)

def scale (N j : ℕ) := 2^j*N

lemma dyadic (n : 0 < N) (l : N < r) (b : r ≤ N^2) :
    level N r ≤ Nat.log 2 N ∧ N ≤ scale N (level N r) ∧
    scale N (level N r) < r ∧ r ≤ 2*scale N (level N r) := by
  have p : 0 < (r-1)/N := (Nat.le_div_iff_mul_le n).mpr (by omega)
  have hi : (r-1)/N ≤ N := Nat.div_le_of_le_mul ((Nat.sub_le _ _).trans (b.trans (pow_two N).le))
  have e := (Nat.le_div_iff_mul_le n).mp (Nat.pow_log_le_self 2 p.ne')
  have w := (Nat.div_lt_iff_lt_mul n).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((r-1)/N))
  rw [pow_succ',mul_assoc] at w
  unfold level scale
  exact ⟨Nat.log_mono_right hi,Nat.le_mul_of_pos_left _ (by positivity),by omega,by omega⟩

lemma log_small (h : ℕ) :
    ∃ D : ℕ, ∀ N ≥ D, (Nat.log 2 N + 1)^h ≤ N := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt (2*h) (by norm_num : (1:ℝ) < 2)
  obtain ⟨d,e⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨2^(d+2),?_⟩
  intro N hn
  have hN := Nat.log_mono_right (b:=2) hn
  rw [Nat.log_pow (by decide)] at hN
  have a : Nat.log 2 N + 1 ≤ (Nat.log 2 N)^2 := by nlinarith
  apply (Nat.pow_le_pow_left a h).trans
  rw [←pow_mul]
  have p : 0 < N := lt_of_lt_of_le (by positivity) hn
  apply le_trans _ (Nat.pow_log_le_self 2 p.ne')
  have g : (Nat.log 2 N:ℝ)^(2*h)/2^(Nat.log 2 N) < 1 := e _ (by omega)
  have lt := (div_lt_one (by positivity)).mp g
  exact_mod_cast lt.le

#print axioms dyadic
#print axioms log_small
end
end SigmaSieve

/-! The large-prime scale need not be observed. Increase the length of each candidate interval by a fixed factor of four. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

open Finset
open SigmaThreeMin (Step)
variable {N q a r b t w z M l h C : ℕ} {T : Finset ℕ}

variable {S : Finset (ℕ × ℕ)}

def Inside (N M z t w : ℕ) (x : ℕ × ℕ) :=
  Edge N M x ∧ lo x=z ∧ t ≤ hi x ∧ hi x ≤ t+w

def Uniform (N M z w h : ℕ) :=
  ∀ t : ℕ, ∀ S : Finset (ℕ × ℕ), (∀ x ∈ S, Inside N M z t w x) → S.card^h ≤ M

lemma expand (u : Uniform N M z w (2*h)) (m : 2^(2*h) ≤ M) :
    Uniform N M z (2*w) h := by
  intro t S g
  rw [←card_filter_add_card_filter_not (fun x => hi x ≤ t+w)]
  apply two_parts _ _ m
  · apply u t
    intro x hx
    obtain ⟨l,r⟩ := mem_filter.mp hx
    obtain ⟨a,b,c,_⟩ := g x l
    exact ⟨a,b,c,r⟩
  apply u (t+w)
  intro x hx
  obtain ⟨l,r⟩ := mem_filter.mp hx
  obtain ⟨a,b,_,e⟩ := g x l
  exact ⟨a,b,by omega,by omega⟩

theorem wide (h : ℕ) (ph : 0 < h) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ M ≥ N, ∀ z, Uniform N M z (4*M) h := by
  obtain ⟨D,u⟩ := minimum (2*(2*h)) (by positivity)
  refine ⟨D+2^(2*(2*h))+2^(2*h),?_⟩
  intro N n M m z
  have hp : 0 < (2:ℕ)^(2*(2*h)) := by positivity
  have hq : 0 < (2:ℕ)^(2*h) := by positivity
  have b : Uniform N M z M (2*(2*h)) := fun t => u N (by omega) M m t z
  rw [show 4*M=2*(2*M) by omega]
  exact expand (expand b (by omega)) (by omega)

#print axioms expand
#print axioms wide
end
end SigmaSieve

/-! Recover a subpower list from one exact minimum and an approximation to the larger prime with error as large as the next squared prime. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

open Finset
open SigmaThreeMin (Step)
variable {N q a r b t w z M l h C : ℕ} {T : Finset ℕ}

lemma union_size {I : Type} (U : Finset I) (f : I → Finset (ℕ × ℕ))
    (ph : 0 < h) (g : U.card^(2*h) ≤ N) (b : ∀ i ∈ U, (f i).card^(2*h) ≤ N) :
    (U.biUnion f).card^h ≤ N := by
  rcases U.eq_empty_or_nonempty with e|l
  · simp [e,Nat.zero_pow ph]
  obtain ⟨w,hw,a⟩ := exists_mem_eq_sup U l (fun z => (f z).card)
  have r : (U.biUnion f).card ≤ U.card*(f w).card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _z ∈ U, (f w).card := by
        apply sum_le_sum
        intro z t
        exact (le_sup (f:=fun z => (f z).card) t).trans a.le
      _ = _ := by simp
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,Nat.mul_comm h]
  apply (Nat.pow_le_pow_left r _).trans
  rw [mul_pow,pow_two]
  exact Nat.mul_le_mul g (b w hw)

theorem recover (h : ℕ) (ph : 0 < h) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ z t : ℕ, ∃ S : Finset (ℕ × ℕ), S.card^h ≤ N ∧
      ∀ q a r b : ℕ, Step N q a r b → min q a=z → max q a ≤ t+r → t ≤ max q a+r →
      (q,a) ∈ S := by
  obtain ⟨D,d⟩ := wide (2*(2*h)) (by positivity)
  obtain ⟨E,e⟩ := log_small (2*h)
  refine ⟨D+E+1,?_⟩
  intro N n z t
  let U := range (Nat.log 2 N+1)
  let W := range (N^2+1) ×ˢ range (N^3+1)
  let f (j : ℕ) := W.filter (Inside N (scale N j) z (t-2*scale N j) (4*scale N j))
  have p : 0 < N := by omega
  have l : U.card^(2*h) ≤ N := by
    rw [show U=range (Nat.log 2 N+1) from rfl,card_range]
    exact e N (by omega)
  have b (j) (hj : j ∈ U) : (f j).card^(2*h) ≤ N := by
    have le : j ≤ Nat.log 2 N := Nat.le_of_lt_succ (mem_range.mp hj)
    have ub : scale N j ≤ N^2 := by
      rw [scale,pow_two]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0 < 2) le).trans
        (Nat.pow_log_le_self 2 p.ne'))
    have lb : N ≤ scale N j := Nat.le_mul_of_pos_left _ (by positivity)
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [←pow_mul,mul_comm (2*h) 2]
    apply le_trans _ ub
    exact d N (by omega) _ lb z (t-2*scale N j) (f j) (fun _ hx => (mem_filter.mp hx).2)
  refine ⟨U.biUnion f,union_size U f ph l b,?_⟩
  intro q a r b s eq d₁ d₂
  obtain ⟨j,l₁,l₂,l₃⟩ := dyadic p s.dst.lq s.dst.base
  refine mem_biUnion.mpr ⟨level N r,mem_range.mpr (Nat.lt_succ_of_le j),mem_filter.mpr ⟨?_,?_⟩⟩
  · exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le s.src.base),
      mem_range.mpr (Nat.lt_succ_of_le s.src.other)⟩
  exact ⟨⟨r,b,s,l₂⟩,eq,show t-2*scale N (level N r) ≤ max q a by omega,
    show max q a ≤ t-2*scale N (level N r)+4*scale N (level N r) by omega⟩

#print axioms union_size
#print axioms recover
end
end SigmaSieve


/-! An exact starting pair at a hit and three observed minima define equivalent common list targets. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

open Finset
open SigmaThreeMin (Step)
open SigmaPairTarget (H1 unique_pair equivalent union_bound)

abbrev Pair := ℕ × ℕ

def Chain (N L : ℕ) (a q : ℕ → ℕ) :=
  (∀ i ≤ L, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
    a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) ∧
  (∀ i < L, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1))

variable {N L : ℕ} {a q : ℕ → ℕ}

lemma Chain.edge (e : Chain N L a q) {i : ℕ} (h : i < L) :
    Step N (q i) (a i) (q (i+1)) (a (i+1)) := by
  obtain ⟨pa,pq,_,_,_,na,nq,w⟩ := e.1 i h.le
  obtain ⟨pb,pr,_,_,_,nb,nr,w'⟩ := e.1 (i+1) h
  exact ⟨⟨pq,pa,nq,na,w⟩,⟨pr,pb,nr,nb,w'⟩,e.2 i h⟩

def Common (observe : Pair → Pair → Pair → Prop) : Prop :=
  ∃ L d T : ℕ, 0 < L ∧
    ∀ N ≥ T, ∃ U : Finset Pair, U.card^(d+1) ≤ N^d ∧
    ∀ a q : ℕ → ℕ, Chain N L a q →
      ∃ i < L, ∃ c ∈ U, observe c (q i,a i) (q (i+1),a (i+1))

def precise (c x _y : Pair) := c=x

theorem from_exact : H1 → Common precise := by
  intro e
  obtain ⟨L,d,T,l,dp,w⟩ := e
  obtain ⟨B,b⟩ := SigmaProgression.list_bound (2*(d+1)) (by omega)
  refine ⟨L,2*d+1,max T B,by omega,?_⟩
  intro N n
  obtain ⟨U,u,r⟩ := w N (by omega)
  choose f s g using fun c : ℕ × ℕ × ℕ => b N (by omega) c.1 c.2.1
  refine ⟨U.biUnion f,union_bound f u s,?_⟩
  intro a q e
  obtain ⟨i,hi,t⟩ := r a q e.1 e.2
  obtain ⟨pa,pq,_,_,_,na,nq,w₀⟩ := e.1 i (by omega)
  obtain ⟨pb,pr,_,_,tr,nb,nr,w₁⟩ := e.1 (i+1) (by omega)
  obtain ⟨pc,ps,_,_,ts,nc,ns,w₂⟩ := e.1 (i+2) hi
  refine ⟨i,by omega,(q i,a i),mem_biUnion.mpr ⟨_,t,?_⟩,rfl⟩
  exact g _ _ _ _ _ _ _ pq pa pr pb ps pc nq na nr nb ns nc w₀ w₁ w₂ tr ts
    (e.2 i (by omega)) (e.2 (i+1) (by omega)) rfl rfl

def follows (z y : Pair) := y.1.Prime ∧ y.2*y.1^2+1=(z.2+1)*(z.1^2+z.1+1)
def later (z : Pair) := if h : ∃ y, follows z y then h.choose else (0,0)

lemma definite {q a r b : ℕ} (p : Step N q a r b) : later (q,a)=(r,b) := by
  unfold later
  split
  · rename_i t
    obtain ⟨l,m⟩ := unique_pair p.dst.qp p.dst.ap t.choose_spec.1
      (Nat.add_right_cancel (t.choose_spec.2.trans p.eq.symm))
    exact Prod.ext l m
  · rename_i t
    exact (t ⟨(r,b),p.dst.qp,p.eq⟩).elim

theorem precise_iff : H1 ↔ Common precise := by
  refine ⟨from_exact,?_⟩
  rintro ⟨L,d,T,l,w⟩
  apply equivalent.mpr
  refine ⟨L,d,T,l,?_⟩
  intro N n
  obtain ⟨U,u,r⟩ := w N n
  refine ⟨U.image (fun x => (lo x,lo (later x))),(Nat.pow_le_pow_left card_image_le _).trans u,?_⟩
  intro a q box step
  have e : Chain N L a q := ⟨box,step⟩
  obtain ⟨i,hi,c,t,eq⟩ := r a q e
  refine ⟨i,hi,mem_image.mpr ⟨c,t,?_⟩⟩
  unfold precise at eq
  rw [eq,definite (e.edge hi)]
  rfl

#print axioms Chain.edge
#print axioms from_exact
#print axioms definite
#print axioms precise_iff
end
end SigmaSieve

/-! Common lists are unchanged by deterministic encodings with uniformly subpower inverse images on prime edges. -/

namespace SigmaSieve
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I J K : Type} {B m d n k x r : ℕ} {s y : ℤ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

open Finset
open SigmaThreeMin (Step)
open SigmaPairTarget (H1 union_bound)

def Decodes (observe : Pair → Pair → Pair → Prop) : Prop :=
  ∀ h : ℕ, 0 < h → ∃ L : ℕ, ∀ N ≥ L, ∀ c : Pair, ∃ S : Finset Pair, S.card^h ≤ N ∧
    ∀ q a r b : ℕ, Step N q a r b → observe c (q,a) (r,b) → (q,a) ∈ S

theorem transfer {observe : Pair → Pair → Pair → Prop}
    (encoder : ∀ x, ∃ c, observe c x (later x)) (decoder : Decodes observe) :
    H1 ↔ Common observe := by
  rw [precise_iff]
  constructor
  · rintro ⟨L,d,T,l,w⟩
    choose c hc using encoder
    refine ⟨L,d,T,l,?_⟩
    intro N n
    obtain ⟨U,u,r⟩ := w N n
    refine ⟨U.image c,(Nat.pow_le_pow_left card_image_le _).trans u,?_⟩
    intro a q e
    obtain ⟨i,hi,x,t,eq⟩ := r a q e
    refine ⟨i,hi,c x,mem_image_of_mem _ t,?_⟩
    unfold precise at eq
    rw [eq,←definite (e.edge hi)]
    apply hc
  rintro ⟨L,d,T,l,w⟩
  obtain ⟨B,b⟩ := decoder (2*(d+1)) (by omega)
  refine ⟨L,2*d+1,max T B,l,?_⟩
  intro N n
  obtain ⟨U,u,r⟩ := w N (by omega)
  choose f s g using b N (by omega)
  refine ⟨U.biUnion f,union_bound f u s,?_⟩
  intro a q e
  obtain ⟨i,hi,x,t,eq⟩ := r a q e
  exact ⟨i,hi,(q i,a i),mem_biUnion.mpr ⟨x,t,g x _ _ _ _ (e.edge hi) eq⟩,rfl⟩

def approx (c x y : Pair) : Prop := lo x=c.1 ∧ hi x ≤ c.2+y.1 ∧ c.2 ≤ hi x+y.1

theorem approx_decodes : Decodes approx := by
  intro h ph
  obtain ⟨L,l⟩ := recover h ph
  refine ⟨L,?_⟩
  intro N n c
  obtain ⟨S,b,u⟩ := l N n c.1 c.2
  exact ⟨S,b,fun q a r b p g => u q a r b p g.1 g.2.1 g.2.2⟩

theorem approximate_iff : H1 ↔ Common approx :=
  transfer (fun x => ⟨(lo x,hi x),rfl,Nat.le_add_right _ _,Nat.le_add_right _ _⟩) approx_decodes

#print axioms transfer
#print axioms approx_decodes
#print axioms approximate_iff
end
end SigmaSieve
