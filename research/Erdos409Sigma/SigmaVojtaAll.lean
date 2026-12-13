import Mathlib
import OAI.NumberTheory.Vojta.Geometry.Ultrafield.BoundedHeight
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.FieldTower
import OAI.NumberTheory.Vojta.Unbounded.RelativeJacobian
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws

/- Source: OpenAI Math (OAI modules at 0a7d702ba75db81ba09de7600adeefcd637588c1), Lean 4.34.1. -/

/-! Elements algebraic over a subfield of small height still have small height. -/

namespace SigmaVojta
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield OAI.NumberTheory.Transcendence.Arith Polynomial

abbrev U (u : Ultrafilter ℕ) := Ultrafield u (fun _ => ℚ)

abbrev liftQ (u : Ultrafilter ℕ) : (ℕ → ℚ) →+* U u := Ultrafield.mk

abbrev small {u : Ultrafilter ℕ} {L : ℕ → ℝ} (hl : Tendsto L u atTop) : Subfield (U u) :=
  bddHeight hl

lemma coeff_height {Q : ℚ[X]} (nz : Q ≠ 0) {x : ℚ} (hx : Q.IsRoot x)
    {d : ℕ} (bd : Q.natDegree ≤ d) :
    height x ≤ Real.log 2 + ∑ j : Fin (d+2), height (Q.coeff j.val) := by
  apply (height_root_le nz hx).trans
  apply add_le_add_right
  apply (projectiveHeight_le_affineHeight _).trans
  let a := fun j : Fin (d+2) => Q.coeff j.val
  suffices h : Set.range Q.coeff ⊆ Set.range a from
    (affineHeight_mono (Set.finite_range a) h).trans (affineHeight_le_sum _)
  rintro _ ⟨n,rfl⟩
  by_cases h : n<d+2
  · exact ⟨⟨n,h⟩,rfl⟩
  refine ⟨⟨d+1,by omega⟩,?_⟩
  change Q.coeff (d+1)=Q.coeff n
  rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

lemma small_poly {u : Ultrafilter ℕ} {L : ℕ → ℝ} (hl : Tendsto L u atTop)
    (Q : (ℕ → ℚ)[X]) (hn : Q.map (liftQ u) ≠ 0)
    (hc : ∀ j, liftQ u (Q.coeff j) ∈ small hl)
    (y : ℕ → ℚ) (he : liftQ u (Q.eval y) = 0) : liftQ u y ∈ small hl := by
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
  have h (j : Fin (d+2)) : ∃ C : ℝ, ∀ᶠ i in u, height (Q.coeff j.val i) ≤ C*L i :=
    mk_mem_bddHeight.mp (hc j.val)
  choose C hC using h
  apply mk_mem_bddHeight.mpr
  refine ⟨Real.log 2+∑ j, C j,?_⟩
  filter_upwards [ne,mk_eq_zero.mp he,eventually_all.mpr hC,hl.eventually (eventually_ge_atTop 1)]
    with i hi hv hh l
  have root : (a i).IsRoot (y i) := by
    change eval ((Pi.evalRingHom (fun _ => ℚ) i) y) (Q.map _) = 0
    rw [eval_map_apply]
    exact hv
  apply (coeff_height hi root (d:=d) natDegree_map_le).trans
  rw [add_mul,Finset.sum_mul]
  apply add_le_add (le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) l)
  apply Finset.sum_le_sum
  intro j _
  rw [show (a i).coeff j.val = Q.coeff j.val i from coeff_map ..]
  exact hh j

theorem closed {u : Ultrafilter ℕ} {L : ℕ → ℝ} (hl : Tendsto L u atTop)
    {K : Type} [Field K] (φ : K →+* U u) (cheap : ∀ a, φ a ∈ small hl)
    {y : U u} (P : K[X]) (hn : P ≠ 0) (he : eval y (P.map φ) = 0) :
    y ∈ small hl := by
  obtain ⟨Q,hq⟩ := Polynomial.map_surjective (liftQ u)
    (fun x => ⟨x.rep,mk_rep _⟩) (P.map φ)
  have m : Q.map (liftQ u) ≠ 0 := hq.symm ▸ (Polynomial.map_ne_zero_iff φ.injective).mpr hn
  have sm (j : ℕ) : liftQ u (Q.coeff j) ∈ small hl := by
    rw [←coeff_map,hq,coeff_map]
    exact cheap _
  have r : liftQ u (Q.eval y.rep)=0 := by
    rw [←eval_map_apply,hq,show liftQ u y.rep=y from mk_rep _]
    exact he
  simpa only [liftQ,mk_rep] using small_poly hl Q m sm y.rep r

#print axioms closed
end
end SigmaVojta

/-! Separate the variable of large height from an arbitrary finite list of smaller coefficients. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded

variable {u : Ultrafilter ℕ} {L H : ℕ → ℝ}

theorem independent (hl : Tendsto L u atTop)
    {K : Type} [Field K] [CharZero K] (φ : K →+* U u)
    {s : Set K} (hs : ∀ x ∈ s, φ x ∈ small hl) {y : K} (hy : φ y ∉ small hl) :
    D ℚ K y ∉ dSpan ℚ s := by
  intro hh
  let E := IntermediateField.adjoin ℚ s
  have hc : E.toSubfield ≤ (small hl).comap φ := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨q,rfl⟩
      exact SubfieldClass.ratCast_mem _ q
    exact fun a ha => hs a ha
  let ψ := φ.comp (algebraMap E K)
  have he : IsAlgebraic E y := IntermediateField.mem_acl.mp (mem_dSpan.mp hh)
  obtain ⟨P,hn,he⟩ := he
  apply hy
  apply closed hl ψ (fun a => hc a.property) P hn
  rw [Polynomial.aeval_def,←Polynomial.eval_map] at he
  rw [show P.map ψ = (P.map (algebraMap E K)).map φ from (Polynomial.map_map ..).symm,
    Polynomial.eval_map_apply,he,map_zero]

open IntermediateField

theorem generate {A : Type} [Finite A] (hl : Tendsto L u atTop)
    (hh : Tendsto H u atTop) (y : U u) (c : A → U u)
    (yl : y ∉ small hl) (yh : y ∈ small hh)
    (cl : ∀ a, c a ∈ small hl) (ch : ∀ a, c a ∈ small hh) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra.EssFiniteType ℚ K)
      (φ : K →+* U u) (z : K) (a : A → K),
      φ z=y ∧ (∀ i, φ (a i)=c i) ∧ D ℚ K z ∉ dSpan ℚ (range a) ∧
      adjoin ℚ (insert z (range a)) = ⊤ ∧
      ∀ w, ∃ C, ∀ᶠ i in u, height ((φ w).rep i) ≤ C*H i := by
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
  refine ⟨K,inferInstance,inferInstance,fg,K.val.toRingHom,z,a,rfl,fun _ => rfl,?_,?_,
    fun w => mem_bddHeight.mp (h w.property)⟩
  · refine independent hl K.val.toRingHom (s:=range a) (y:=z) ?_ yl
    rintro _ ⟨i,rfl⟩
    exact cl i
  suffices t : letI : Algebra ℚ K := K.algebra'; adjoin ℚ (insert z (range a)) = ⊤ from t
  apply lift_injective K
  rw [IntermediateField.lift_top,lift_adjoin,Set.image_insert_eq,←Set.range_comp]
  rfl

#print axioms independent
#print axioms generate
end
end SigmaVojta

/-! A common set of logarithmic differentials for the small parameters. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded

variable {A I K : Type} [Field K] [CharZero K]

structure Frame (y : K) (a : A → K) (m : I → A) (b : Basis (Option I) K Ω[K⁄ℚ]) : Prop where
  main : b none = D ℚ K y
  param : ∀ i, b (some i) = dlog ℚ (a (m i))
  spans : Submodule.span K (range (b ∘ some)) = dSpan ℚ (range a)
  nz : ∀ i, a (m i) ≠ 0

theorem frame [Finite A] (y : K) (a : A → K)
    (h : D ℚ K y ∉ dSpan ℚ (range a)) (g : IntermediateField.adjoin ℚ (insert y (range a))=⊤) :
    ∃ (I : Type) (_ : Fintype I) (m : I → A) (b : Basis (Option I) K Ω[K⁄ℚ]), Frame y a m b := by
  classical
  obtain ⟨J,m,inj,he,li⟩ := exists_linearIndependent' K (dlog ℚ ∘ a)
  let _ : Finite J := Finite.of_injective m inj
  have hspan : Submodule.span K (range ((dlog ℚ ∘ a) ∘ m)) = dSpan ℚ (range a) := by
    rw [he,range_comp,span_dlog_eq]
  let v := fun j : Option J => j.casesOn' (D ℚ K y) ((dlog ℚ ∘ a) ∘ m)
  have lind : LinearIndependent K v :=
    li.option (by rw [hspan]; exact h)
  have vspan : ⊤ ≤ Submodule.span K (range v) := by
    have full : dSpan ℚ (insert y (range a)) = ⊤ :=
      dSpan_eq_top.mpr (by rw [g]; exact top_unique (IntermediateField.le_acl _))
    have eq : range v=insert (D ℚ K y) (range ((dlog ℚ ∘ a) ∘ m)) := by
      ext x
      constructor
      · rintro ⟨_|j,rfl⟩
        · exact mem_insert ..
        exact mem_insert_of_mem _ ⟨j,rfl⟩
      rintro (rfl|⟨j,rfl⟩)
      · exact ⟨none,rfl⟩
      exact ⟨some j,rfl⟩
    rw [eq,Submodule.span_insert,hspan,←full,dSpan,Set.image_insert_eq,Submodule.span_insert]
    exact le_rfl
  refine ⟨J,Fintype.ofFinite J,m,Basis.mk lind vspan,?_,?_,?_,?_⟩
  · rw [Basis.coe_mk]; rfl
  · intro i; rw [Basis.coe_mk]; rfl
  · rw [Basis.coe_mk]; exact hspan
  intro i heq
  apply li.ne_zero i
  change dlog ℚ (a (m i))=0
  rw [heq,dlog,inv_zero,zero_smul]

variable [Fintype I] [DecidableEq I]

def column (b : Basis (Option I) K Ω[K⁄ℚ]) : Ω[K⁄ℚ] →ₗ[K] K :=
  b.det.toMultilinearMap.toLinearMap b none

lemma column_main (b : Basis (Option I) K Ω[K⁄ℚ]) : column b (b none)=1 := by
  change b.det (Function.update b none (b none))=1
  rw [Function.update_eq_self,Basis.det_self]

lemma column_param (b : Basis (Option I) K Ω[K⁄ℚ]) (i : I) : column b (b (some i))=0 := by
  change b.det (Function.update b none (b (some i)))=0
  exact b.det.map_eq_zero_of_eq _ (i:=none) (j:=some i) (by simp) (by simp)

def chart (a : A → K) (m : I → A) (x : K) (j : Option I) : K :=
  j.elim x (a ∘ m)

namespace Frame
variable {y : K} {a : A → K} {m : I → A} {b : Basis (Option I) K Ω[K⁄ℚ]} (p : Frame y a m b)
include p

lemma dy : column b (D ℚ K y)=1 := p.main ▸ column_main b

lemma dc (j : A) : column b (D ℚ K (a j))=0 := by
  have le : dSpan ℚ (range a) ≤ LinearMap.ker (column b) := by
    rw [←p.spans,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact column_param b i
  exact le (D_mem_dSpan (mem_range_self j))

lemma jac (x : K) :
    b.det (fun j => dlog ℚ (chart a m x j)) = column b (D ℚ K x)/x := by
  have eq : (fun j => dlog ℚ (chart a m x j)) = Function.update b none (dlog ℚ x) := by
    funext j
    cases j with
    | none => simp [chart]
    | some i => simp [chart,p.param]
  rw [eq]
  change column b (dlog ℚ x)=_
  rw [dlog,map_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]

end Frame

#print axioms frame
#print axioms Frame.jac
end
end SigmaVojta

/-! Logarithmic derivatives of two quadratics with moving coefficients. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded

inductive Param | a | b | c | d
deriving DecidableEq

instance : Fintype Param := ⟨{.a,.b,.c,.d}, by intro i; cases i <;> decide⟩
inductive Axis | middle | first | second
deriving DecidableEq

instance : Fintype Axis := ⟨{.middle,.first,.second}, by intro i; cases i <;> decide⟩

def poly {R : Type} [CommRing R] (y : R) (q : Param → R) : Axis → R
  | .middle => y
  | .first => q .a*y^2+q .b
  | .second => q .c*(y^2+y)+q .d

def slope {R : Type} [CommRing R] (y : R) (q : Param → R) : Axis → R
  | .middle => 1
  | .first => 2*q .a*y
  | .second => q .c*(2*y+1)

def ratio {R : Type} [Field R] (y : R) (q : Param → R) (j : Axis) :=
  slope y q j / poly y q j

theorem Frame.deriv {I K : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    {y : K} {q : Param → K} {m : I → Param} {b : Basis (Option I) K Ω[K⁄ℚ]}
    (p : Frame y q m b) (j : Axis) :
    column b (D ℚ K (poly y q j)) = slope y q j := by
  cases j <;> simp [poly,slope,map_add,Derivation.leibniz,Derivation.leibniz_pow,p.dc,p.dy,
    map_nsmul,smul_eq_mul] <;> ring

theorem Frame.logdet {I K : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    {y : K} {q : Param → K} {m : I → Param} {b : Basis (Option I) K Ω[K⁄ℚ]}
    (p : Frame y q m b) (j : Axis) :
    ratio y q j = b.det (fun k => dlog ℚ (chart q m (poly y q j) k)) := by
  rw [p.jac,p.deriv,ratio]

-- Uses the ultrafield evaluation argument from OpenAI's Vojta proof.
-- Source: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/HigherAbc/HyperplaneJacobian.lean
lemma eval_quot {K : Type} [Field K] {u : Ultrafilter ℕ}
    (φ : K →+* U u) :
    ArithmeticJacobian.IsEval u (fun z => (φ z).rep) where
  zero := mk_eq_zero.mp (by rw [mk_rep, map_zero])
  one := (mk_eq_mk (y := 1)).mp (by rw [mk_rep, map_one, map_one])
  add x y := (mk_eq_mk (y := (φ x).rep + (φ y).rep)).mp (by simp)
  mul x y := (mk_eq_mk (y := (φ x).rep * (φ y).rep)).mp (by simp)

lemma transport {K : Type} [Field K] {u : Ultrafilter ℕ} (φ : K →+* U u)
    {y : K} {q : Param → K} {Y : ℕ → ℚ} {Q : ℕ → Param → ℚ}
    (hy : φ y=liftQ u Y) (hq : ∀ l, φ (q l)=liftQ u (fun i => Q i l)) (j : Axis) :
    φ (poly y q j) = liftQ u (fun i => poly (Y i) (Q i) j) ∧
    φ (slope y q j) = liftQ u (fun i => slope (Y i) (Q i) j) ∧
    φ (ratio y q j) = liftQ u (fun i => ratio (Y i) (Q i) j) := by
  let t l i := Q i l
  have hp : φ (poly y q j) = liftQ u (fun i => poly (Y i) (Q i) j) := by
    have e : (fun i => poly (Y i) (Q i) j) = poly Y t j := by cases j <;> rfl
    rw [e]
    cases j <;> simp only [poly,map_mul,map_pow,map_add,hy,hq,t]
  have hs : φ (slope y q j) = liftQ u (fun i => slope (Y i) (Q i) j) := by
    have e : (fun i => slope (Y i) (Q i) j) = slope Y t j := by
      funext i
      cases j <;> simp [slope,t]
    rw [e]
    cases j <;> simp only [slope,map_one,map_ofNat,map_mul,map_add,hy,hq,t]
  refine ⟨hp,hs,?_⟩
  rw [ratio,map_div₀,hp,hs]
  exact (mk_div (fun i => slope (Y i) (Q i) j) (fun i => poly (Y i) (Q i) j)).symm

lemma cheap_Q {u : Ultrafilter ℕ} {H : ℕ → ℝ} (lim : Tendsto H u atTop) :
    NegligibleFieldCost u H (fun _ => ℚ) :=
  ⟨fun _ => 1,fun _ => one_pos,fun C => lim.eventually (eventually_ge_atTop (C 1 * cost 1 ℚ))⟩

#print axioms Frame.logdet
#print axioms transport
#print axioms cheap_Q
end
end SigmaVojta

/-! The rational Vojta upper bound for the three logarithmic derivative charts. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian

instance : Nonempty Axis := ⟨.middle⟩

def localValue {I : Type} (m : I → Param) (Y : ℚ) (Q : Param → ℚ)
    (v : Place ℚ) (j : Axis) : ℝ :=
  Real.log (v.abv (ratio Y Q j)) - penalty v (chart Q m (poly Y Q j))

def score {I : Type} (m : I → Param) (Y : ℚ) (Q : Param → ℚ) (sel : Place ℚ → Axis) : ℝ :=
  ∑ᶠ v : Place ℚ, v.weight * localValue m Y Q v (sel v)

variable {u : Ultrafilter ℕ} {H L : ℕ → ℝ} {Y : ℕ → ℚ} {Q : ℕ → Param → ℚ}

lemma Frame.upper {I K : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    [Algebra.EssFiniteType ℚ K]
    {y : K} {q : Param → K} {m : I → Param} {b : Basis (Option I) K Ω[K⁄ℚ]}
    (p : Frame y q m b) (φ : K →+* U u)
    (hy : φ y=liftQ u Y) (hq : ∀ l, φ (q l)=liftQ u (fun i => Q i l))
    (hp : ∀ i j, poly (Y i) (Q i) j ≠ 0) (hs : ∀ i j, slope (Y i) (Q i) j ≠ 0)
    (lim : Tendsto H u atTop)
    (ht : ∀ z, ∃ C, ∀ᶠ i in u, height ((φ z).rep i) ≤ C*H i)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in u, ∀ sel, score m (Y i) (Q i) sel ≤ charge ℚ ℚ + ε*H i := by
  let f := fun j => chart q m (poly y q j)
  have l := transport φ hy hq
  have hf : ∀ j k, f j k ≠ 0 := by
    intro j k
    cases k with
    | some k => exact p.nz k
    | none =>
      change poly y q j ≠ 0
      have t : φ (poly y q j) ≠ 0 := by
        rw [(l j).1]
        exact mk_ne_zero.mpr (.of_forall fun i => hp i j)
      exact fun h => t (by rw [h,map_zero])
  have hr (j) : ratio y q j ≠ 0 := by
    have t : φ (ratio y q j) ≠ 0 := by
      rw [(l j).2.2]
      exact mk_ne_zero.mpr (.of_forall fun i => div_ne_zero (hs i j) (hp i j))
    exact fun h => t (by rw [h,map_zero])
  have hd : ∃ r : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ r := ⟨_,fun _ => le_rfl⟩
  have w := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd lim (cheap_Q lim) ht b f hf (ratio y q) p.logdet hr he
  have ev : ∀ᶠ i in u, ∀ j, ratio (Y i) (Q i) j=(φ (ratio y q j)).rep i :=
    eventually_all.mpr fun j => mk_eq_iff.mp (l j).2.2.symm
  have ef : ∀ᶠ i in u, ∀ j k, chart (Q i) m (poly (Y i) (Q i) j) k=(φ (f j k)).rep i := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    cases k with
    | none => exact mk_eq_iff.mp (l j).1.symm
    | some k => exact mk_eq_iff.mp (hq (m k)).symm
  filter_upwards [ev,ef,w] with i aj ax h sel
  simpa only [score,localValue,←aj,←ax] using h sel

theorem upper (hl : Tendsto L u atTop) (hh : Tendsto H u atTop)
    (yl : liftQ u Y ∉ small hl) (yh : liftQ u Y ∈ small hh)
    (cl : ∀ k, liftQ u (fun i => Q i k) ∈ small hl)
    (ch : ∀ k, liftQ u (fun i => Q i k) ∈ small hh)
    (hp : ∀ i j, poly (Y i) (Q i) j ≠ 0) (hs : ∀ i j, slope (Y i) (Q i) j ≠ 0)
    {ε : ℝ} (he : 0<ε) :
    ∃ (I : Type) (_ : Fintype I) (m : I → Param), ∀ᶠ i in u, ∀ sel,
      score m (Y i) (Q i) sel ≤ charge ℚ ℚ + ε*H i := by
  classical
  obtain ⟨K,_,_,_,φ,y,q,hy,hq,ind,gen,ht⟩ :=
    generate hl hh (liftQ u Y) (fun k => liftQ u (fun i => Q i k)) yl yh cl ch
  obtain ⟨I,fi,m,b,r⟩ := frame y q ind gen
  exact ⟨I,fi,m,r.upper φ hy hq hp hs hh ht he⟩

#print axioms upper
end
end SigmaVojta

/-! Finite-place estimates with integer certificates for the resultants. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open Real (log)

def ord (v : FinPlace ℚ) (x : ℤ) := -log (v.abv (x:ℚ))

namespace ord
variable (v : FinPlace ℚ)

lemma unit_bound (x : ℤ) : v.abv (x:ℚ) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v.abv)
    (fun _ => by simp) v.isNonarchimedean

lemma nonneg (x : ℤ) : 0 ≤ ord v x :=
  neg_nonneg.mpr (Real.log_nonpos (apply_nonneg _ _) (unit_bound v x))

lemma pos {x : ℤ} (hx : x≠0) : 0 < v.abv (x:ℚ) :=
  v.abv.pos (by exact_mod_cast hx)

lemma mul {a b : ℤ} (ha : a≠0) (hb : b≠0) :
    ord v (a*b) = ord v a+ord v b := by
  unfold ord
  rw [Int.cast_mul,map_mul,Real.log_mul (pos v ha).ne' (pos v hb).ne',neg_add]

lemma sq {a b : ℤ} (ha : a≠0) (hb : b≠0) :
    ord v (a*b^2) = ord v a+2*ord v b := by
  rw [pow_two,mul v ha (mul_ne_zero hb hb),mul v hb hb,two_mul]

lemma linear {a b z : ℤ} (A B : ℤ) (nz : z≠0) (eq : z=A*a+B*b) :
    min (ord v a) (ord v b) ≤ ord v z := by
  have le (r s : ℤ) : v.abv ((r*s:ℤ):ℚ) ≤ v.abv (s:ℚ) := by
    rw [Int.cast_mul,map_mul]
    exact mul_le_of_le_one_left (apply_nonneg _ _) (unit_bound v r)
  have t : v.abv (z:ℚ) ≤ max (v.abv (a:ℚ)) (v.abv (b:ℚ)) := by
    rw [eq,Int.cast_add]
    exact (v.isNonarchimedean _ _).trans (max_le_max (le _ _) (le _ _))
  rcases le_max_iff.mp t with h|h
  · exact min_le_of_left_le (neg_le_neg (Real.log_le_log (pos v nz) h))
  exact min_le_of_right_le (neg_le_neg (Real.log_le_log (pos v nz) h))

lemma nonunit {x : ℤ} (hx : x≠0) (h : v.abv (x:ℚ) ≠ 1) :
    step v.place ≤ ord v x := by
  have lt := lt_of_le_of_ne (unit_bound v x) h
  have ge : v.step ≤ v.abv ((x:ℚ)⁻¹) := by
    apply le_of_not_gt
    rw [v.abv_lt_step_iff,map_inv₀,inv_le_one₀ (pos v hx)]
    exact lt.not_ge
  rw [step_eq_log,ord,←Real.log_inv,←map_inv₀]
  exact Real.log_le_log v.step_pos ge

lemma unit_of_lt {x : ℤ} (hx : x ≠ 0) (h : ord v x < step v.place) :
    v.abv (x:ℚ) = 1 := by
  by_contra k
  exact h.not_ge (nonunit v hx k)

end ord

#print axioms ord.linear
#print axioms ord.nonunit
end
end SigmaVojta

/-! The local saving from the square part of either quadratic value. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open Real (log)

def params (q : Param → ℤ) := q .a*q .b*q .c*q .d
def rational (q : Param → ℤ) (k : Param) : ℚ := q k
def localInt {I : Type} (m : I → Param) (y : ℤ) (q : Param → ℤ) (v : FinPlace ℚ) (j : Axis) :=
  localValue m y (rational q) v.place j

lemma poly_cast (y : ℤ) (q : Param → ℤ) (j : Axis) :
    poly (y:ℚ) (rational q) j = ((poly y q j : ℤ) : ℚ) := by
  cases j <;> simp [poly,rational]

lemma slope_cast (y : ℤ) (q : Param → ℤ) (j : Axis) :
    slope (y:ℚ) (rational q) j = ((slope y q j : ℤ) : ℚ) := by
  cases j <;> simp [slope,rational]

variable {I : Type} (m : I → Param) {q : Param → ℤ} (v : FinPlace ℚ)

lemma params_nz (hq : ∀ k, q k≠0) : params q ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (hq _) (hq _)) (hq _)) (hq _)

lemma ord_param (hq : ∀ k, q k≠0) (k : Param) : ord v (q k) ≤ ord v (params q) := by
  rw [params,ord.mul v (mul_ne_zero (mul_ne_zero (hq _) (hq _)) (hq _)) (hq _),
    ord.mul v (mul_ne_zero (hq _) (hq _)) (hq _),ord.mul v (hq _) (hq _)]
  cases k <;> linarith only [ord.nonneg v (q .a),ord.nonneg v (q .b),
    ord.nonneg v (q .c),ord.nonneg v (q .d)]

lemma penalty_integer (hq : ∀ k, q k≠0) {x t : ℤ} (hx : x≠0) (ht : t≠0) :
    penalty v.place (chart (rational q) m ((t*x^2:ℤ):ℚ)) ≤
      ord v (params q) + ord v t + ord v x := by
  by_cases le : step v.place ≤ ord v (params q) + ord v t + ord v x
  · exact (penalty_le ..).trans le
  have np := ord.nonneg v (params q)
  have nt := ord.nonneg v t
  have nx := ord.nonneg v x
  have units : ∀ k, v.place.abv (chart (rational q) m ((t*x^2:ℤ):ℚ) k)=1 := by
    intro k
    cases k with
    | some i =>
      exact ord.unit_of_lt v (hq (m i)) (by linarith only [nt,nx,le,ord_param v hq (m i)])
    | none =>
      change v.abv ((t*x^2:ℤ):ℚ)=1
      rw [Int.cast_mul,Int.cast_pow,map_mul,map_pow,
        ord.unit_of_lt v ht (by linarith),ord.unit_of_lt v hx (by linarith)]
      norm_num
  rw [penalty_of_unit units]
  positivity

lemma local_saving (hq : ∀ k, q k≠0) {y x t : ℤ} {j : Axis} (hx : x≠0) (ht : t≠0)
    (h : poly y q j=t*x^2) (hs : slope y q j ≠ 0) :
    ord v x - ord v (slope y q j) - ord v (params q) ≤ localInt m y q v j := by
  have eq : log (v.place.abv (ratio (y:ℚ) (rational q) j)) =
      ord v t + 2*ord v x - ord v (slope y q j) := by
    rw [ratio,slope_cast,poly_cast,h,map_div₀]
    change log (v.abv ((slope y q j:ℤ):ℚ) / v.abv ((t*x^2:ℤ):ℚ))=_
    rw [Real.log_div (ord.pos v hs).ne' (ord.pos v (mul_ne_zero ht (pow_ne_zero 2 hx))).ne',
      ←ord.sq v ht hx]
    unfold ord
    ring
  rw [localInt,localValue,eq,poly_cast,h]
  linarith only [penalty_integer m v hq hx ht]

lemma local_default (hq : ∀ k, q k≠0) {y : ℤ} (hy : y≠0) :
    -ord v (params q) ≤ localInt m y q v .middle := by
  have s : slope y q .middle≠0 := one_ne_zero
  have h := local_saving m v hq (x:=1) one_ne_zero hy
    (show poly y q .middle=y*1^2 by simp [poly]) s
  simpa [slope] using h

#print axioms local_saving
#print axioms local_default
end
end SigmaVojta

/-! Bound all overlaps by the two discriminants and the resultant. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open Real (log)

def discF (q : Param → ℤ) := 2*q .b
def discG (q : Param → ℤ) := 4*q .d-q .c
def res (q : Param → ℤ) :=
  q .a*(q .a*q .d-q .b*q .c)^2 + q .b*(q .a*q .c)^2
def losses (q : Param → ℤ) := params q * discF q * discG q * res q

lemma sep (v : FinPlace ℚ) (y : ℤ) (q : Param → ℤ) (hr : res q ≠ 0) :
    min (ord v (poly y q .first)) (ord v (poly y q .second)) ≤ ord v (res q) := by
  let L := q .a*q .d-q .b*q .c-q .a*q .c*y
  apply ord.linear v ((q .a*q .c)^2-q .a*q .c*L) (q .a^2*L) hr
  unfold res poly L
  ring

lemma smoothF (v : FinPlace ℚ) (y : ℤ) (q : Param → ℤ) (hd : discF q ≠ 0) :
    min (ord v (poly y q .first)) (ord v (slope y q .first)) ≤ ord v (discF q) := by
  apply ord.linear v 2 (-y) hd
  unfold discF poly slope
  ring

lemma smoothG (v : FinPlace ℚ) (y : ℤ) (q : Param → ℤ) (hd : discG q ≠ 0) :
    min (ord v (poly y q .second)) (ord v (slope y q .second)) ≤ ord v (discG q) := by
  apply ord.linear v 4 (-(2*y+1)) hd
  unfold discG poly slope
  ring

structure Pair (y x z t r : ℤ) (q : Param → ℤ) : Prop where
  middle : 0<y
  left : 0<x
  right : 0<z
  tp : 0<t
  rp : 0<r
  qn : ∀ k, q k≠0
  dn : discF q ≠ 0
  en : discG q ≠ 0
  rn : res q ≠ 0
  fx : poly y q .first=t*x^2
  gz : poly y q .second=r*z^2

namespace Pair
variable {y x z t r : ℤ} {q : Param → ℤ} (s : Pair y x z t r q)
include s

lemma lnz : losses q ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (params_nz s.qn) s.dn) s.en) s.rn

lemma fne (j : Axis) : poly y q j ≠ 0 := by
  cases j with
  | middle => exact s.middle.ne'
  | first => rw [s.fx]; exact mul_ne_zero s.tp.ne' (pow_ne_zero _ s.left.ne')
  | second => rw [s.gz]; exact mul_ne_zero s.rp.ne' (pow_ne_zero _ s.right.ne')

lemma sne (j : Axis) : slope y q j ≠ 0 := by
  have yp := s.middle
  cases j with
  | middle => exact one_ne_zero
  | first => exact mul_ne_zero (mul_ne_zero (by decide) (s.qn _)) yp.ne'
  | second => exact mul_ne_zero (s.qn _) (by omega)

lemma finite_lower {I : Type} (m : I → Param) (v : FinPlace ℚ) :
    ∃ j, ord v x+ord v z-ord v (losses q) ≤ localInt m y q v j := by
  have p := params_nz s.qn
  rw [losses,ord.mul v (mul_ne_zero (mul_ne_zero p s.dn) s.en) s.rn,
    ord.mul v (mul_ne_zero p s.dn) s.en,ord.mul v p s.dn]
  have a := local_default m v s.qn s.middle.ne'
  have b := local_saving m v s.qn s.left.ne' s.tp.ne' s.fx (s.sne _)
  have c := local_saving m v s.qn s.right.ne' s.rp.ne' s.gz (s.sne _)
  have xf : ord v x ≤ ord v (poly y q .first) := by
    rw [s.fx,ord.sq v s.tp.ne' s.left.ne']
    linarith only [ord.nonneg v x,ord.nonneg v t]
  have zg : ord v z ≤ ord v (poly y q .second) := by
    rw [s.gz,ord.sq v s.rp.ne' s.right.ne']
    linarith only [ord.nonneg v z,ord.nonneg v r]
  rcases min_le_iff.mp (sep v y q s.rn) with f|g
  · rcases min_le_iff.mp (smoothG v y q s.en) with l|l
    · exact ⟨.middle,by linarith only [xf,zg,f,l,a,ord.nonneg v (discF q)]⟩
    exact ⟨.second,by linarith only [xf,f,l,c,ord.nonneg v (discF q)]⟩
  rcases min_le_iff.mp (smoothF v y q s.dn) with l|l
  · exact ⟨.middle,by linarith only [xf,zg,g,l,a,ord.nonneg v (discG q)]⟩
  exact ⟨.first,by linarith only [zg,g,l,b,ord.nonneg v (discG q)]⟩

end Pair

#print axioms sep
#print axioms Pair.finite_lower
end
end SigmaVojta

/-! The finite-place gains exceed the cost at infinity when both square roots are large. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open Real (log)

open Gauge

lemma inf_log (v : NumberField.InfinitePlace ℚ) (x : ℤ) :
    log ((Place.inf v).abv (x : ℚ)) = log (x:ℝ) := by
  change log (v (x:ℚ))=_
  rw [v.map_intCast,Int.norm_eq_abs,Real.log_abs]

lemma inf_eq {I : Type} (m : I → Param) (y : ℤ) (q : Param → ℤ)
    (v : NumberField.InfinitePlace ℚ) :
    localValue m y (rational q) (.inf v) .middle = -log (y:ℝ) := by
  have hp (f : Option I → ℚ) : penalty (.inf v) f=0 :=
    le_antisymm (penalty_le _ _) (penalty_nonneg _ _)
  rw [localValue,hp,sub_zero,ratio,slope,poly,one_div,map_inv₀,Real.log_inv,inf_log]

namespace Pair
variable {y x z t r : ℤ} {q : Param → ℤ} (s : Pair y x z t r q)
include s

lemma pn (j : Axis) : poly (y:ℚ) (rational q) j ≠ 0 := by
  rw [poly_cast]
  exact_mod_cast s.fne j

lemma sn (j : Axis) : slope (y:ℚ) (rational q) j ≠ 0 := by
  rw [slope_cast]
  exact_mod_cast s.sne j

lemma hn {I : Type} [Finite I] (m : I → Param) (sel : Place ℚ → Axis) :
    HasMean (fun v => localValue m y (rational q) v (sel v)) (score m y (rational q) sel) := by
  have hf (j : Axis) (k : Option I) :
      chart (rational q) m (poly (y:ℚ) (rational q) j) k ≠ 0 := by
    cases k with
    | none => exact s.pn j
    | some i =>
      change (q (m i) : ℚ) ≠ 0
      exact_mod_cast s.qn (m i)
  exact ⟨(finiteSupport_log (ratio (y:ℚ) (rational q)) sel).sub (finiteSupport_penalty hf sel),rfl⟩

theorem lower {I : Type} [Finite I] (m : I → Param) :
    ∃ sel, log (x:ℝ)+log (z:ℝ)-log (losses q:ℝ)-log (y:ℝ) ≤ score m y (rational q) sel := by
  let L := log (x:ℝ)+log (z:ℝ)-log (losses q:ℝ)-log (y:ℝ)
  have pick (v : Place ℚ) : ∃ j, arch v L + log (v.abv (losses q:ℚ)) -
      log (v.abv (x:ℚ)) - log (v.abv (z:ℚ)) ≤ localValue m y (rational q) v j := by
    cases v with
    | inf v =>
      refine ⟨.middle,?_⟩
      rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),inf_log,inf_log,inf_log,inf_eq]
      unfold L
      exact le_of_eq (by ring)
    | fin v =>
      obtain ⟨j,hj⟩ := s.finite_lower m v
      refine ⟨j,?_⟩
      rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h))]
      apply le_trans _ hj
      simp only [Place.abv_fin,ord]
      exact le_of_eq (by ring)
  choose sel h using pick
  have a := (((hasMean_arch (P:=Place ℚ) L).add
    (hasMean_log (losses q:ℚ))).sub (hasMean_log (x:ℚ))).sub (hasMean_log (z:ℚ))
  have l := a.le (s.hn m sel) h
  exact ⟨sel,by simpa only [add_zero,sub_zero] using l⟩

end Pair

#print axioms Pair.lower
end
end SigmaVojta

/-! Polynomial overlap costs are small even when the coefficients move. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open Real (log)

def lossExpr {R : Type} [CommRing R] (p : Param → R) : R :=
  p .a*p .b*p .c*p .d*(2*p .b)*(4*p .d-p .c)*
    (p .a*(p .a*p .d-p .b*p .c)^2 + p .b*(p .a*p .c)^2)

lemma losses_small {u : Ultrafilter ℕ} {L : ℕ → ℝ} (hl : Tendsto L u atTop)
    {q : ℕ → Param → ℤ} (hc : ∀ k, liftQ u (fun i => rational (q i) k) ∈ small hl) :
    liftQ u (fun i => (losses (q i):ℚ)) ∈ small hl := by
  let p k i := rational (q i) k
  have h : (fun i => (losses (q i):ℚ)) = lossExpr p := by
    funext i
    simp [lossExpr,p,rational,losses,params,discF,discG,res]
  rw [h]
  have a0 : liftQ u (p .a) ∈ small hl := hc _
  have b0 : liftQ u (p .b) ∈ small hl := hc _
  have c0 : liftQ u (p .c) ∈ small hl := hc _
  have d0 : liftQ u (p .d) ∈ small hl := hc _
  simp only [lossExpr,map_mul,map_add,map_sub,map_pow,map_ofNat]
  exact mul_mem
    (mul_mem
      (mul_mem (mul_mem (mul_mem (mul_mem a0 b0) c0) d0) (mul_mem (ofNat_mem _ _) b0))
      (sub_mem (mul_mem (ofNat_mem _ _) d0) c0))
    (add_mem (mul_mem a0 (pow_mem (sub_mem (mul_mem a0 d0) (mul_mem b0 c0)) _))
      (mul_mem b0 (pow_mem (mul_mem a0 c0) _)))

lemma log_of_int {w : ℤ} (wp : w ≠ 0) : height (w:ℚ)=log (w:ℝ) := by
  have t : 1 ≤ |(w:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |w| by have := abs_pos.mpr wp; omega)
  rw [height_intCast,Int.norm_eq_abs,max_eq_right t,Real.log_abs]

theorem impossible {u : Ultrafilter ℕ} {L : ℕ → ℝ} (hl : Tendsto L u atTop)
    {y x z t r : ℕ → ℤ} {q : ℕ → Param → ℤ}
    (s : ∀ i, Pair (y i) (x i) (z i) (t i) (r i) (q i))
    (smallC : ∀ i k, height (rational (q i) k) ≤ L i)
    (big : ∀ C : ℝ, ∀ᶠ i in u, C * L i < log (y i:ℝ))
    (prod : ∀ i, 2*log (y i:ℝ) ≤ log (x i:ℝ) + log (z i:ℝ) + L i) :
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
    (by norm_num : (0:ℝ)<1/2)
  obtain ⟨D0,hD⟩ := mk_mem_bddHeight.mp (losses_small (q:=q) hl cl)
  obtain ⟨i,b0,c0,d0,e0⟩ :=
    (h.and (hD.and ((big (2*D0+4)).and (hl.eventually (eventually_ge_atTop (charge ℚ ℚ)))))).exists
  obtain ⟨sel,lo⟩ := (s i).lower m
  have hi := lo.trans (b0 sel)
  rw [log_of_int (s i).lnz] at c0
  unfold H at hi
  linarith only [hi,c0,d0,e0,prod i]

#print axioms losses_small
#print axioms impossible
end
end SigmaVojta

/-! Uniform polynomial height bound for simultaneous square multiples of the two quadratics. -/

namespace SigmaVojta
noncomputable section
open Filter Set Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open Real (log)

theorem uniform_log :
    ∃ C : ℕ, ∀ y x z t r q, Pair y x z t r q → ∀ L : ℝ, 1 ≤ L →
      (∀ k, height (rational q k) ≤ L) →
      2*log (y:ℝ) ≤ log (x:ℝ)+log (z:ℝ)+L →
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

lemma log_scale {B : ℤ} (b4 : 4 ≤ B) : 1 ≤ log (B:ℝ) := by
  have h : (2:ℝ)^2 ≤ B := by norm_num; exact_mod_cast b4
  apply le_trans _ (Real.log_le_log (by norm_num) h)
  rw [Real.log_pow]
  norm_num
  linarith [Real.log_two_gt_d9]

lemma roots_log {u y B : ℤ} (up : 0<u) (yp : 0<y) (bp : 0<B)
    (h : y^2 ≤ B*u^2) :
    2*log (y:ℝ) ≤ log (B:ℝ)+2*log (u:ℝ) := by
  have t := Real.log_le_log (by positivity : 0<(y:ℝ)^2) (show (y:ℝ)^2 ≤ B*(u:ℝ)^2 by
    exact_mod_cast h)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at t
  norm_num at t
  exact t

theorem uniform :
    ∃ C : ℕ, 0<C ∧ ∀ y x z t r q, Pair y x z t r q → ∀ B : ℤ, 4 ≤ B →
      (∀ k, |q k| ≤ B) → y^2 ≤ B*x^2 → y^2 ≤ B*z^2 → y ≤ B^C := by
  obtain ⟨C,w⟩ := uniform_log
  refine ⟨C+1,Nat.succ_pos _,?_⟩
  intro y x z t r q s B b4 hc p1 p2
  have bp : 0<B := by omega
  have lb := log_scale b4
  have cost (k : Param) : height (rational q k) ≤ log (B:ℝ) := by
    rw [rational,log_of_int (s.qn _),←Real.log_abs]
    exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast s.qn k)) (by exact_mod_cast hc k)
  have h := w y x z t r q s _ lb cost (by
    linarith only [roots_log s.left s.middle bp p1,roots_log s.right s.middle bp p2])
  have yp : 0<(y:ℝ) := by exact_mod_cast s.middle
  have up : log (y:ℝ) ≤ log ((B:ℝ)^(C+1)) := by
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one]
    linarith only [h,lb]
  exact_mod_cast (Real.log_le_log_iff yp (by positivity)).mp up

#print axioms uniform_log
#print axioms uniform
end
end SigmaVojta

/-! Consecutive quadratic transitions with variable coefficients and offsets. -/

namespace SigmaVojta
noncomputable section
open Real (log)

lemma res_pos {A B C D : ℤ} (a0 : 0<A) (b0 : B<0) (c0 : 0<C) (d0 : C<4*D) :
    0 < A*(A*D-B*C)^2+B*(A*C)^2 := by
  have p : 0<A^2*(-B)*C*(4*D-C) :=
    mul_pos (mul_pos (mul_pos (pow_pos a0 _) (neg_pos.mpr b0)) c0) (sub_pos.mpr d0)
  have n : 0 ≤ A*(A*D+B*C)^2 := mul_nonneg a0.le (sq_nonneg _)
  exact (add_pos_of_nonneg_of_pos n p).trans_eq (by ring)

def label (A B C D : ℤ) : Param → ℤ
  | .a => A
  | .b => B
  | .c => C
  | .d => D

lemma build_pair {y x z t r A B C D : ℤ} (yp : 0<y) (xp : 0<x) (zp : 0<z)
    (tp : 0<t) (rp : 0<r) (a0 : 0<A) (b0 : B<0) (c0 : 0<C) (d0 : C<4*D)
    (p : A*y^2+B=t*x^2) (g : C*(y^2+y)+D=r*z^2) :
    Pair y x z t r (label A B C D) := by
  refine ⟨yp,xp,zp,tp,rp,?_,?_,?_,(res_pos a0 b0 c0 d0).ne',p,g⟩
  · intro k; cases k <;> simp only [label] <;> omega
  · simp only [discF,label]; omega
  simp only [discG,label]; omega

def transition (x y B : ℤ) : Prop :=
  0<x ∧ 0<y ∧ ∃ U P Q Z : ℤ, 0<U ∧ 0<Q ∧ 3*Q≤P ∧ 0≤Z ∧
    U≤B ∧ P≤B ∧ Q≤B ∧ Z≤B ∧ U*y^2+Q=P*(x^2+x+1)+Z

lemma transition.right {x y B : ℤ} (h : transition x y B) : y^2 ≤ 8*B*(2*x+1)^2 := by
  obtain ⟨xp,_,U,P,Q,Z,up,qp,lo,_,_,pb,_,zb,eq⟩ := h
  have bp : 0<B := by omega
  calc
    _ ≤ U*y^2+Q := (le_mul_of_one_le_left (sq_nonneg _) (show 1≤U by omega)).trans
      (le_add_of_nonneg_right qp.le)
    _ = _ := eq
    _ ≤ B*(x^2+x+1)+B := add_le_add (mul_le_mul_of_nonneg_right pb (by positivity)) zb
    _ ≤ _ := by nlinarith [mul_nonneg bp.le (sq_nonneg x),mul_pos bp xp]

lemma transition.left {x y B : ℤ} (h : transition x y B) : x^2 ≤ 8*B*y^2 := by
  obtain ⟨xp,yp,U,P,Q,Z,up,qp,lo,zp,ub,_,qb,_,eq⟩ := h
  have bp : 0<B := by omega
  calc
    _ ≤ P*(x^2+x+1)+Z := by
      have a0 := le_mul_of_one_le_left (show 0 ≤ x^2+x+1 by positivity) (show 1≤P by omega)
      omega
    _ = U*y^2+Q := eq.symm
    _ ≤ B*y^2+B := add_le_add (mul_le_mul_of_nonneg_right ub (sq_nonneg _)) qb
    _ ≤ _ := by nlinarith [le_mul_of_one_le_right bp.le (show 1≤y^2 by nlinarith)]

theorem two_links :
    ∃ C : ℕ, 0<C ∧ ∀ x y z B : ℤ, transition x y B → transition y z B → y ≤ (8*B)^C := by
  obtain ⟨C,cp,w⟩ := uniform
  refine ⟨C,cp,?_⟩
  intro x y z B e f
  have ex := e.right
  have ez := f.left
  obtain ⟨xp,yp,U,P,Q,Z,up,qp,lo,zp,ub,pb,qb,zb,eq⟩ := e
  obtain ⟨_,zp2,V,R,S,W,vp,sp,lo2,wp,vb,rb,sb,wb,eq2⟩ := f
  have h := build_pair (x:=2*x+1) (y:=y) (z:=z) (t:=P) (r:=V)
    (A:=4*U) (B:=4*Q-4*Z-3*P) (C:=R) (D:=R+W-S)
    yp (by omega) zp2 (by omega) vp (by omega) (by omega) (by omega) (by omega)
    (by linear_combination 4*eq) (by linear_combination -eq2)
  apply w _ _ _ _ _ _ h _ (by omega) _ ex ez
  intro k
  cases k <;> rw [label,abs_le] <;> omega

def Link (x y B : ℕ) : Prop :=
  0<x ∧ 0<y ∧ ∃ U P Q Z : ℕ, 0<U ∧ 0<Q ∧ 3*Q≤P ∧
    U≤B ∧ P≤B ∧ Q≤B ∧ Z≤B ∧ U*y^2+Q=P*(x^2+x+1)+Z

lemma Link.cast {x y B : ℕ} (h : Link x y B) : transition x y B := by
  obtain ⟨p,r,U,P,Q,Z,up,qp,lo,ub,pb,qb,zb,eq⟩ := h
  exact ⟨by omega,by omega,U,P,Q,Z,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by exact_mod_cast eq⟩

theorem link_bound :
    ∃ C : ℕ, 0<C ∧ ∀ x y z B : ℕ, Link x y B → Link y z B → y ≤ (8*B)^C := by
  obtain ⟨C,cp,w⟩ := two_links
  exact ⟨C,cp,fun _ _ _ _ h g => by exact_mod_cast w _ _ _ _ h.cast g.cast⟩

#print axioms link_bound
end
end SigmaVojta

/-! Following F = sigma - 1 through arbitrary strings of terms admitting a simple prime. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/262853
theorem sigma_sq_bound (u : ℕ) : σ 1 u ≤ u^2 := by
  have sub : u.divisors ⊆ Icc 1 u :=
    fun _ hp => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hp, Nat.divisor_le hp⟩
  have cnt := card_le_card sub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at cnt
  rw [sigma_one_apply, pow_two]
  have h := sum_le_card_nsmul u.divisors id u fun _ hp => Nat.divisor_le hp
  simpa only [id, smul_eq_mul] using le_trans h (show u.divisors.card • u ≤ u*u by
    simpa only [smul_eq_mul] using Nat.mul_le_mul_right u cnt)

lemma sigma_ge {d : ℕ} (h : 1<d) : 1+d ≤ σ 1 d := by
  have sub : {1,d} ⊆ d.divisors := by
    intro k hk
    rcases mem_insert.mp hk with rfl|hd
    · exact Nat.one_mem_divisors.mpr (by omega)
    · rw [mem_singleton.mp hd]
      exact Nat.mem_divisors_self _ (by omega)
  rw [sigma_one_apply]
  simpa [h.ne] using (sum_le_sum_of_subset (f:=id) sub)

structure Half (p w A M P Q Z : ℕ) : Prop where
  mp : 0<M
  qp : 0<Q
  lo : 3*Q≤P
  mb : M≤A
  pb : P≤A^2
  zb : Z≤P*M
  eqn : M*w+Q=P*(p^2+p+1)+Z

lemma start {d p w : ℕ} (hd : 1<d) (pr : p.Prime) (co : d.Coprime p)
    (step : w+1=σ 1 (d*p^2)) :
    Half p w d 1 (σ 1 d) 1 0 := by
  have val : σ 1 (p^2)=p^2+p+1 := by
    rw [sigma_one_apply_prime_pow pr]
    norm_num [sum_range_succ]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime (co.pow_right 2),val] at step
  have ge := sigma_ge hd
  exact ⟨by decide,by decide,by omega,by omega,sigma_sq_bound _,by omega,
    by simpa only [one_mul,add_zero] using step⟩

lemma Half.next {p w A M P Q Z c r w' : ℕ} (h : Half p w A M P Q Z)
    (hc : 1<c) (pr : r.Prime) (co : c.Coprime r)
    (eq : w=c*r) (step : w'+1=σ 1 w) :
    Half p w' (A*c) (M*c) (P*σ 1 c) (Q*σ 1 c) (σ 1 c * Z + M*c*(σ 1 c - 1)) := by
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

lemma Half.finish {p y m A M P Q Z T : ℕ} (h : Half p (m*y^2) A M P Q Z)
    (pp : 0<p) (yp : 0<y) (mp : 0 < m) (mt : m≤T) (at' : A≤T) :
    Link p y (T^3) := by
  have hM := h.mb.trans at'
  have hP := h.pb.trans (Nat.pow_le_pow_left at' 2)
  have h2 : T^2 ≤ T^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have lo := h.lo
  refine ⟨pp,yp,M*m,P,Q,Z,Nat.mul_pos h.mp mp,h.qp,lo,?_,hP.trans h2,by omega,?_,?_⟩
  · exact (Nat.mul_le_mul hM mt).trans (by rw [←sq]; exact h2)
  · exact h.zb.trans ((Nat.mul_le_mul hP hM).trans_eq (pow_succ _ 2).symm)
  · rw [mul_assoc]
    exact h.eqn

#print axioms Half.finish
end
end SigmaVojta

/-! Three prime squares separated by arbitrarily many terms with a simple prime. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma


def SimpleRow (x c : ℕ) : Prop := 1<c ∧ ∃ q : ℕ, q.Prime ∧ c.Coprime q ∧ x=c*q

def SquareRow (x c p : ℕ) : Prop := 1<c ∧ p.Prime ∧ c.Coprime p ∧ x=c*p^2

variable {x c : ℕ → ℕ} {i j k p q r : ℕ}

theorem follow (step : ∀ n, x (n+1)+1=σ 1 (x n))
    (a : SquareRow (x i) (c i) p) (ij : i<j)
    (rows : ∀ l, i<l → l<j → SimpleRow (x l) (c l)) :
    ∃ M P Q Z, Half p (x j) (∏ l ∈ Ico i j, c l) M P Q Z := by
  induction j, ij using Nat.le_induction with
  | base =>
    rw [prod_Ico_succ_top le_rfl, Ico_self, prod_empty, one_mul]
    obtain ⟨hc,pr,co,v⟩ := a
    exact ⟨_,_,_,_,start hc pr co (v ▸ step i)⟩
  | succ n hn ih =>
    obtain ⟨M,P,Q,Z,h⟩ := ih (fun l il ln => rows l il (by omega))
    obtain ⟨hc,t,pr,co,eq⟩ := rows n hn (by omega)
    rw [prod_Ico_succ_top (by omega)]
    exact ⟨_,_,_,_,h.next hc pr co eq (step n)⟩

theorem span_link (step : ∀ n, x (n+1)+1=σ 1 (x n)) (ij : i<j)
    (a : SquareRow (x i) (c i) p) (b : SquareRow (x j) (c j) q)
    (rows : ∀ l, i<l → l<j → SimpleRow (x l) (c l))
    {T : ℕ} (ht : (∏ l ∈ Ico i (j+1), c l) ≤ T) :
    Link p q (T^3) := by
  obtain ⟨M,P,Q,Z,h⟩ := follow step a ij rows
  rw [b.2.2.2] at h
  have cj : 0<c j := Nat.zero_lt_of_lt b.1
  rw [prod_Ico_succ_top ij.le] at ht
  exact h.finish a.2.1.pos b.2.1.pos cj
    ((Nat.le_mul_of_pos_left _ (h.mp.trans_le h.mb)).trans ht)
    ((Nat.le_mul_of_pos_right _ cj).trans ht)

theorem triple :
    ∃ C : ℕ, 0<C ∧ ∀ x c : ℕ → ℕ, (∀ n, x (n+1)+1=σ 1 (x n)) →
    ∀ i j k p q r, i<j → j<k →
    SquareRow (x i) (c i) p → SquareRow (x j) (c j) q → SquareRow (x k) (c k) r →
    (∀ l, i<l → l<k → l≠j → SimpleRow (x l) (c l)) →
    x j ≤ (2*(∏ l ∈ Ico i (k+1), c l))^C := by
  obtain ⟨C,_,bound⟩ := link_bound
  refine ⟨3*C*2+1,by omega,?_⟩
  intro x c step i j k p q r ij jk a b d rows
  let T := ∏ l ∈ Ico i (k+1), c l
  have good : ∀ l ∈ Ico i (k+1), 1≤c l := by
    intro l hl
    obtain ⟨il,lk⟩ := mem_Ico.mp hl
    by_cases ei : l=i
    · exact ei.symm ▸ a.1.le
    by_cases ej : l=j
    · exact ej.symm ▸ b.1.le
    by_cases ek : l=k
    · exact ek.symm ▸ d.1.le
    exact (rows l (by omega) (by omega) ej).1.le
  have sm : ∀ u v, i≤u → v≤k+1 → (∏ l ∈ Ico u v, c l) ≤ T := by
    intro u v iu vk
    apply prod_le_prod_of_subset_of_one_le _ (fun l hl _ => good l hl)
    intro l h
    exact mem_Ico.mpr ⟨iu.trans (mem_Ico.mp h).1,(mem_Ico.mp h).2.trans_le vk⟩
  have cj : c j ≤ T := by
    simpa using sm j (j+1) ij.le (by omega)
  have u := span_link step ij a b (fun l hl h => rows l hl (by omega) h.ne)
    (sm i (j+1) le_rfl (by omega))
  have v := span_link step jk b d (fun l hl h => rows l (by omega) h hl.ne')
    (sm j (k+1) ij.le le_rfl)
  have qt := bound _ _ _ _ u v
  change x j ≤ (2*T)^(3*C*2+1)
  rw [b.2.2.2,pow_succ' (2*T),pow_mul,pow_mul,
      show (2*T)^3=8*T^3 by ring]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left qt 2)

#print axioms triple
end
end SigmaVojta
