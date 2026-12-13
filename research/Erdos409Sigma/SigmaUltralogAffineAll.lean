import SigmaUltralogAll

/-! Gain at the primes of a divisor of an affine form, with only one charge for the union of prime supports. -/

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

variable {A I K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {x w s y d : ℕ}

lemma mark_order (v : FinPlace ℚ) (co : w.Coprime d) (dv : w ∣ y)
    (yp : 0< y) (dp : 0< d) (hw : 0< ord v w) :
    ord v w ≤ log (v.abv ((d:ℚ)/y)) := by
  have e : (1:ℤ)=w.gcdA d*w + w.gcdB d*d := by
    have h := Nat.gcd_eq_gcd_ab w d
    rw [co.gcd_eq_one,Nat.cast_one] at h
    simpa only [mul_comm _ (Nat.gcdA w d),mul_comm _ (Nat.gcdB w d)] using h
  have u := ord.linear v (a:=w) (b:=d) _ _ one_ne_zero e
  rw [ord_one] at u
  have z := (min_le_iff.mp u).resolve_left hw.not_ge
  have le : ord v w≤ ord v y := by
    obtain ⟨k,rfl⟩ := dv
    have a : w≠0 := (Nat.pos_of_mul_pos_right yp).ne'
    have b : k≠0 := (Nat.pos_of_mul_pos_left yp).ne'
    rw [Nat.cast_mul,ord.mul v (by exact_mod_cast a) (by exact_mod_cast b)]
    exact le_add_of_nonneg_right (ord.nonneg ..)
  rw [←Int.cast_natCast (R:=ℚ) d,←Int.cast_natCast (R:=ℚ) y,map_div₀,
    Real.log_div (ord.pos v (by exact_mod_cast dp.ne' : (d:ℤ)≠0)).ne'
      (ord.pos v (by exact_mod_cast yp.ne' : (y:ℤ)≠0)).ne']
  unfold ord at *
  linarith

lemma baseline (v : FinPlace ℚ) (P : I → ℚ) (g : v.abv (d:ℚ)=1 → ∀ j, v.abv (P j)=1) :
    penalty v.place P ≤ fee (d:ℚ) v.place := by
  by_cases h : v.abv (d:ℚ)=1
  · rw [penalty_of_unit (g h)]
    exact fee_nn ..
  rw [fee_eq (v:=v.place) (x:=(d:ℚ)) h]
  exact penalty_le ..

#print axioms mark_order
#print axioms baseline
end
end SigmaUltralog

/-! Change a logarithmic chart only at primes dividing the marked output. -/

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

variable {A I K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {x w s y d : ℕ}

def benefit (w d : ℕ) (j : ℚ) (v : Place ℚ) :=
  arch v (log (w:ℝ)) - log (v.abv (w:ℚ)) + log (v.abv j) - fee (d:ℚ) v

theorem two_choices (F : Bool → I → ℚ) (J : Bool → ℚ) (jn : J false≠0)
    (jr : J true=J false*((x:ℚ)/y))
    (dv : w ∣ y) (co : w.Coprime x) (xp : 0< x) (yp : 0< y)
    (wd : w ∣ d) (base : ∀ v : FinPlace ℚ, v.abv (d:ℚ)=1 → ∀ j, v.abv (F false j)=1)
    (v : Place ℚ) :
    ∃ k, benefit w d (J false) v ≤ log (v.abv (J k))-penalty v (F k) := by
  cases v with
  | inf v =>
    refine ⟨false,?_⟩
    unfold benefit
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),
      ← Int.cast_natCast (R:=ℚ) w,inf_log,Int.cast_natCast,sub_self,zero_add]
    exact sub_le_sub_left (le_trans (penalty_le ..) (fee_nn ..)) _
  | fin v =>
    unfold benefit
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h)),
      zero_sub,←Int.cast_natCast (R:=ℚ) w,Place.abv_fin]
    change ∃ k, ord v w+log (v.abv (J false))-fee (d:ℚ) v.place ≤
      log (v.abv (J k))-penalty v.place (F k)
    by_cases pos : 0< ord v w
    · refine ⟨true,?_⟩
      have nd : v.abv (d:ℚ)≠1 := by
        intro h
        have u := unit_dvd v wd h
        rw [ord,Int.cast_natCast,u,Real.log_one] at pos
        simp at pos
      have z := mark_order v co dv yp xp pos
      have a : v.abv (J false)≠0 := (v.abv.pos jn).ne'
      have b : v.abv ((x:ℚ)/y)≠0 := (v.abv.pos (by positivity : (x:ℚ)/y≠0)).ne'
      rw [jr,map_mul,Real.log_mul a b,fee_eq (v:=v.place) (x:=(d:ℚ)) nd]
      apply sub_le_sub _ (penalty_le ..)
      rw [add_comm]
      exact add_le_add_right z _
    exact ⟨false,sub_le_sub (add_le_of_nonpos_left (le_of_not_gt pos)) (baseline v _ (base v))⟩

lemma benefit_bound [Finite I] (F : Bool → I → ℚ) (J : Bool → ℚ) (fnz : ∀ k i, F k i≠0)
    (dp : 0< d) (pick : ∀ v, ∃ k, benefit w d (J false) v ≤ log (v.abv (J k))-penalty v (F k))
    (L : ℝ) (h : ∀ sel : Place ℚ → Bool, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (J (sel v))) - penalty v (F (sel v))) ≤ L) :
    log (w:ℝ)-log (rad d:ℝ) ≤ L := by
  choose sel hs using pick
  have left : HasMean (benefit w d (J false)) (log (w:ℝ)-cost (d:ℚ)) := by
    have m := (((hasMean_arch (P:=Place ℚ) (log (w:ℝ))).sub
      (hasMean_log (w:ℚ))).add (hasMean_log (J false))).sub
      (fee_mean (by exact_mod_cast dp.ne' : (d:ℚ)≠0))
    rw [sub_zero,add_zero] at m
    exact m
  have right : HasMean (fun v => log (v.abv (J (sel v)))-penalty v (F (sel v)))
      (∑ᶠ v : Place ℚ, v.weight * (log (v.abv (J (sel v)))-penalty v (F (sel v)))) :=
    ⟨(finiteSupport_log J sel).sub (finiteSupport_penalty fnz sel),rfl⟩
  exact (sub_le_sub_left (cost_rad dp) _).trans ((left.le right hs).trans (h sel))

#print axioms two_choices
#print axioms benefit_bound
end
end SigmaUltralog

/-! A nontrivial equation after specializing the parameters, even when the parameters satisfy their own relations. -/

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

variable {A I K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {x w s y d : ℕ}

abbrev Family (A : Type) := Polynomial (MvPolynomial A ℚ)

def specialize (P : Family A) (q : A → K) : Polynomial K :=
  P.map (MvPolynomial.aeval q).toRingHom

def cuts (P : Family A) (x : K) (q : A → K) : Prop :=
  specialize P q ≠ 0 ∧ (specialize P q).eval x=0

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem equation {x : K} {q : A → K} (h : D ℚ K x ∈ dSpan ℚ (Set.range q)) :
    ∃ P : Family A, cuts P x q := by
  have a : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range q)) x :=
    IntermediateField.mem_acl.mp (mem_dSpan.mp h)
  have g : IsAlgebraic (Algebra.adjoin ℚ (Set.range q)) x := a.restrictScalars _
  rw [Algebra.adjoin_range_eq_range_aeval] at g
  let f : MvPolynomial A ℚ →ₐ[ℚ] K := MvPolynomial.aeval q
  change IsAlgebraic f.range x at g
  obtain ⟨Q,hQ,v⟩ := g
  have onto : Function.Surjective f.rangeRestrict.toRingHom := by
    intro y
    obtain ⟨z,hz⟩ := y.property
    exact ⟨z,Subtype.ext hz⟩
  obtain ⟨P,he⟩ := Polynomial.map_surjective _ onto Q
  have e : specialize P q=Q.map (algebraMap f.range K) := by
    rw [←he,Polynomial.map_map]
    rfl
  refine ⟨P,?_⟩
  rw [cuts,e]
  rw [Polynomial.aeval_def,←Polynomial.eval_map] at v
  exact ⟨(Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective f.range K)).mpr hQ,v⟩

#print axioms equation
end
end SigmaUltralog

/-! Specialization of a polynomial relation in the ultrafield implies the same nonzero specialization along the ultrafilter. -/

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

variable {A I K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {x w s y d : ℕ}

open Polynomial

lemma family_map {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (P : Family A) (q : A → R) (φ : R →+* S) :
    (P.map (MvPolynomial.aeval q).toRingHom).map φ =
      P.map (MvPolynomial.aeval (fun j => φ (q j))).toRingHom := by
  rw [Polynomial.map_map]
  exact congrArg (fun f : MvPolynomial A ℚ →ₐ[ℚ] S => P.map f.toRingHom)
    (MvPolynomial.comp_aeval q φ.toRatAlgHom)

lemma transfer_equation (P : Family A) (φ : K →+* U u)
    (z : K) (a : A → K) (X : ℕ → ℕ) (q : ℕ → A → ℕ)
    (ex : φ z=N u X) (ea : ∀ j, φ (a j)=Z u q j) (g : cuts P z a) :
    ∀ᶠ i in u, cuts P (X i:ℚ) (fun j => (q i j:ℚ)) := by
  let Q : (ℕ → ℚ)[X] := P.map (MvPolynomial.aeval
    (fun j : A => fun i : ℕ => (q i j:ℚ))).toRingHom
  have e : Q.map (liftQ u)=(specialize P a).map φ := by
    unfold Q specialize
    rw [family_map,family_map]
    simp only [ea,Z,N]
  obtain ⟨ne,he⟩ := g
  have m : Q.map (liftQ u)≠0 := by rw [e]; exact (Polynomial.map_ne_zero_iff φ.injective).mpr ne
  have eq : liftQ u (Q.eval (fun i => (X i:ℚ)))=0 := by
    rw [← eval_map_apply,e,show liftQ u (fun i => (X i:ℚ))=φ z from ex.symm,
      eval_map_apply,he,map_zero]
  obtain ⟨j,hj⟩ : ∃ j, (Q.map (liftQ u)).coeff j ≠ 0 := by
    by_contra! h
    apply m
    ext j
    rw [h,coeff_zero]
  rw [coeff_map] at hj
  filter_upwards [mk_ne_zero.mp hj,mk_eq_zero.mp eq] with i hi he
  let ψ := Pi.evalRingHom (fun _ => ℚ) i
  have w : specialize P (fun j => (q i j:ℚ))=Q.map ψ := by
    unfold specialize Q
    rw [family_map]
    rfl
  rw [cuts,w]
  refine ⟨?_,?_⟩
  · intro e0
    have f := congrArg (fun p : ℚ[X] => p.coeff j) e0
    rw [coeff_map,coeff_zero] at f
    exact hi f
  change eval (ψ (fun i => (X i:ℚ))) (Q.map ψ)=0
  rw [eval_map_apply]
  exact he

lemma independent_input (φ : K →+* U u)
    (z : K) (a : A → K) (X : ℕ → ℕ) (q : ℕ → A → ℕ)
    (ex : φ z=N u X) (ea : ∀ j, φ (a j)=Z u q j)
    (avoid : ∀ P : Family A, ∀ᶠ i in u, ¬cuts P (X i:ℚ) (fun j => (q i j:ℚ))) :
    D ℚ K z ∉ dSpan ℚ (Set.range a) := by
  intro h
  obtain ⟨P,hP⟩ := equation h
  obtain ⟨i,h1,h2⟩ := ((transfer_equation P φ z a X q ex ea hP).and (avoid P)).exists
  exact h2 h1

#print axioms transfer_equation
#print axioms independent_input
end
end SigmaUltralog

/-! The two logarithmic Jacobians associated to an affine map with polynomial coefficients. -/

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

variable {A I K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {φ : K →+* U u} {z : K} {a : A → K} {m : I → A}
variable {b : Basis (Option I) K Ω[K⁄ℚ]}

lemma slope_zero [Fintype I] [DecidableEq I] (r : Frame z a m b) (P : MvPolynomial A ℕ) :
    column b (D ℚ K (MvPolynomial.aeval a P))=0 := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg,add_zero]
  | mul_X f j hf =>
    rw [map_mul,MvPolynomial.aeval_X,Derivation.leibniz,map_add,map_smul,map_smul,
      r.dc,hf,smul_zero,smul_zero,add_zero]

def side {R : Type} (x y : R) : Bool → R
  | false => x
  | true => y

lemma pair_jac [Fintype I] [DecidableEq I] (r : Frame z a m b)
    (P Q : MvPolynomial A ℕ) {s y : K} (es : s=MvPolynomial.aeval a P)
    (ey : y=s*z+MvPolynomial.aeval a Q) (j : Bool) :
    side (1/z) (s/y) j =
      b.det (fun l => dlog ℚ (chart a m (side z y j) l)) := by
  rw [r.jac]
  cases j with
  | false => rw [side,side,r.dy]
  | true =>
    have h : column b (D ℚ K s)=0 := es.symm ▸ slope_zero r P
    rw [side,side,ey,map_add,map_add,slope_zero r Q,Derivation.leibniz,map_add,
      map_smul,map_smul,r.dy,h,smul_eq_mul,mul_one,smul_zero,add_zero,add_zero]

lemma eval_coeff (a : A → K) (P : MvPolynomial A ℕ) (q : ℕ → A → ℕ)
    (h : ∀ j, φ (a j)=Z u q j) :
    φ (MvPolynomial.aeval a P)=N u (fun i => MvPolynomial.eval (q i) P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [MvPolynomial.aeval_C,MvPolynomial.eval_C]
    change φ (n:K)=liftQ u (n:ℕ → ℚ)
    rw [map_natCast,map_natCast]
  | add f g hf hg =>
    rw [map_add,map_add,hf,hg]
    simp only [N,map_add,Nat.cast_add]
    rw [←map_add]
    rfl
  | mul_X f j hf =>
    rw [map_mul,map_mul,hf,MvPolynomial.aeval_X,h]
    simp only [Z,N,map_mul,MvPolynomial.eval_X,Nat.cast_mul]
    rw [←map_mul]
    rfl

#print axioms slope_zero
#print axioms pair_jac
#print axioms eval_coeff
end
end SigmaUltralog

/-! An integer specialization pays for all the parameters once, even at primes common to several entries. -/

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

variable {A I K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {x w s y d : ℕ}

structure Marked (x s y w : ℕ) (q : A → ℕ) : Prop where
  xp : 0< x
  sp : 0< s
  yp : 0< y
  qp : ∀ j, 0< q j
  dv : w ∣ y
  co : w.Coprime (s*x)

variable [Fintype A] {q : A → ℕ}

def supportCost (x w : ℕ) (q : A → ℕ) := w*(x*∏ j, q j)

def bill (x w : ℕ) (q : A → ℕ) :=
  log (w:ℝ)-log (rad (supportCost x w q):ℝ)

def marks (x y : ℕ) (q : A → ℕ) (m : I → A) (j : Bool) :=
  chart (fun l => (q l:ℚ)) m (side (x:ℚ) (y:ℚ) j)

def slopes (x s y : ℕ) := side (1/(x:ℚ)) ((s:ℚ)/y)

lemma Marked.bound [Finite I] (g : Marked x s y w q) (m : I → A)
    (L : ℝ) (h : ∀ sel : Place ℚ → Bool, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (slopes x s y (sel v))) - penalty v (marks x y q m (sel v))) ≤ L) :
    bill x w q ≤ L := by
  have xp := g.xp
  have yp := g.yp
  have sp := g.sp
  have wp := Nat.pos_of_dvd_of_pos g.dv g.yp
  have pp : 0<∏ j, q j := Finset.prod_pos (fun j _ => g.qp j)
  apply benefit_bound (marks x y q m) (slopes x s y) _
    (show 0< supportCost x w q from Nat.mul_pos wp (Nat.mul_pos xp pp)) _ L h
  · intro k i
    cases i with
    | none => cases k <;> simp only [marks,chart,Option.elim_none,side] <;> positivity
    | some i => change (q (m i):ℚ)≠0; exact_mod_cast (g.qp _).ne'
  · intro v
    refine two_choices _ _ (x:=s*x) (y:=y) ?_ ?_ g.dv g.co
      (Nat.mul_pos sp xp) yp (dvd_mul_right ..) ?_ v
    · simp only [slopes,side]
      positivity
    · simp only [slopes,side,Nat.cast_mul]
      field_simp
    intro v hv i
    cases i with
    | none =>
      change v.abv (x:ℚ)=1
      exact unit_dvd v (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hv
    | some i =>
      change v.abv (q (m i):ℚ)=1
      have dv : q (m i) ∣ ∏ j, q j := Finset.dvd_prod_of_mem _ (Finset.mem_univ (m i))
      exact unit_dvd v (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dv _) _) hv

#print axioms Marked.bound
end
end SigmaUltralog

/-! The relative Jacobian bound for the two charts of a marked affine form. -/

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

variable {A I K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {φ : K →+* U u} {z : K} {a : A → K} {m : I → A}
variable {b : Basis (Option I) K Ω[K⁄ℚ]}

variable [Fintype A] [Fintype I] [DecidableEq I]
variable {X S Y W T : ℕ → ℕ} {q : ℕ → A → ℕ}

lemma N_add (u : Ultrafilter ℕ) (x y : ℕ → ℕ) :
    N u (fun i => x i+y i) = N u x+N u y := by
  unfold N
  rw [←map_add]
  simp only [Nat.cast_add]
  rfl

omit [CharZero K] in
lemma pair_transport {s y : K} (ex : φ z=N u X) (es : φ s=N u S) (ey : φ y=N u Y)
    (k : Bool) :
    φ (side (1/z) (s/y) k)=liftQ u (fun i => slopes (X i) (S i) (Y i) k) := by
  cases k <;> simp only [side,slopes,map_div₀,map_one,ex,es,ey,N,liftQ]
  · rw [←map_one (liftQ u)]
    unfold liftQ
    rw [←mk_div]
    rfl
  rw [←mk_div]
  rfl

theorem frame_compare [Algebra.EssFiniteType ℚ K] (model : Model H φ)
    (r : Frame z a m b) (P Q : MvPolynomial A ℕ) {s y : K}
    (ps : s=MvPolynomial.aeval a P) (py : y=s*z+MvPolynomial.aeval a Q)
    (g : ∀ i, Marked (X i) (S i) (Y i) (W i) (q i))
    (ex : φ z=N u X) (es : φ s=N u S) (ey : φ y=N u Y)
    (ea : ∀ j, φ (a j)=Z u q j) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in u, bill (X i) (W i) (q i) ≤ charge ℚ ℚ + ε*H i := by
  let f (k : Bool) := chart a m (side z y k)
  let J := side (1/z) (s/y)
  have xn : z≠0 := (map_ne_zero φ).mp (ex ▸ N_ne u fun i => (g i).xp)
  have sn : s≠0 := (map_ne_zero φ).mp (es ▸ N_ne u fun i => (g i).sp)
  have yn : y≠0 := (map_ne_zero φ).mp (ey ▸ N_ne u fun i => (g i).yp)
  have hf (k l) : f k l≠0 := by
    cases l with
    | none => cases k
              · exact xn
              exact yn
    | some l => exact r.nz l
  have hj (k) : J k≠0 := by
    cases k
    · exact div_ne_zero one_ne_zero xn
    exact div_ne_zero sn yn
  have ht := fun z => mem_bddHeight.mp (model.ht z)
  have hd : ∃ l : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ l := ⟨_,fun _ => le_rfl⟩
  have bound := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd model.lim (cheap_Q model.lim) ht b f hf J (pair_jac r P Q ps py) hj he
  have ev : ∀ᶠ i in u, ∀ k, slopes (X i) (S i) (Y i) k=(φ (J k)).rep i :=
    eventually_all.mpr fun j => mk_eq_iff.mp (pair_transport ex es ey j).symm
  have ef : ∀ᶠ i in u, ∀ k l, marks (X i) (Y i) (q i) m k l=(φ (f k l)).rep i := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro l
    cases l with
    | none =>
      cases k
      · exact mk_eq_iff.mp ex.symm
      exact mk_eq_iff.mp ey.symm
    | some l => exact mk_eq_iff.mp (ea (m l)).symm
  filter_upwards [ev,ef,bound] with i aj ax h
  apply (g i).bound m
  intro sel
  simpa only [←aj,←ax] using h sel

#print axioms pair_transport
#print axioms frame_compare
end
end SigmaUltralog

/-! When the input avoids every fixed nontrivial specialization, the logarithmic excess of the marked divisor is negligible. -/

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

variable {A : Type} [Fintype A]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {X S Y W T : ℕ → ℕ} {q : ℕ → A → ℕ}


lemma bounded_input (hl : Tendsto H u atTop) (hp : ∀ i, 0< X i)
    (h : ∀ i, log (X i:ℝ)≤ H i) : N u X ∈ small hl := by
  apply mk_mem_bddHeight.mpr
  refine ⟨1,.of_forall fun i => ?_⟩
  rw [log_nat (hp i).ne',one_mul]
  exact h i

theorem limit_affine (hl : Tendsto H u atTop) (P Q : MvPolynomial A ℕ)
    (ps : ∀ i, S i=MvPolynomial.eval (q i) P)
    (py : ∀ i, Y i=S i*X i+MvPolynomial.eval (q i) Q)
    (g : ∀ i, Marked (X i) (S i) (Y i) (W i) (q i))
    (hX : ∀ i, log (X i:ℝ)≤ H i)
    (hq : ∀ i j, log (q i j:ℝ)≤ H i)
    (avoid : ∀ R : Family A, ∀ᶠ i in u, ¬cuts R (X i:ℚ) (fun j => (q i j:ℚ))) :
    Tiny u H (fun i => bill (X i) (W i) (q i)) := by
  obtain ⟨K,f,cz,fg,φ,z,a,ex,ea,model,gen⟩ := makeModel hl (N u X) (Z u q)
    (bounded_input hl (fun i => (g i).xp) hX)
    (fun j => bounded_input hl (X:=fun i => q i j) (fun i => (g i).qp j) (fun i => hq i j))
  obtain ⟨I,fi,m,b,r⟩ := frame z a (independent_input φ z a X q ex ea avoid) gen
  let s := MvPolynomial.aeval a P
  let y := s*z+MvPolynomial.aeval a Q
  have es : φ s=N u S := by
    unfold s
    rw [eval_coeff a P q ea]
    exact congrArg (N u) (funext fun i => (ps i).symm)
  have ey : φ y=N u Y := by
    unfold y
    rw [map_add,map_mul,es,ex,eval_coeff a Q q ea,←N_mul,←N_add]
    exact congrArg (N u) (funext fun i => (py i).symm)
  intro ε he
  have h : 0< ε/2 := by positivity
  have v := frame_compare model r P Q rfl rfl g ex es ey ea h
  filter_upwards [v,(Tiny.const hl (charge ℚ ℚ)) _ h] with i hv hi
  linarith

#print axioms limit_affine
end
end SigmaUltralog

/-! Uniformity outside finitely many polynomial families by enumerating coefficient tables. -/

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

variable {A : Type} [Fintype A]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {X S Y W T : ℕ → ℕ} {q : ℕ → A → ℕ}


lemma enumerate (A : Type) [Fintype A] : ∃ f : ℕ → Family A, Function.Surjective f := by
  obtain ⟨g,hg⟩ := exists_surjective_nat (AddMonoidAlgebra (MvPolynomial A ℚ) ℕ)
  let e := (Polynomial.toFinsuppIso (MvPolynomial A ℚ)).symm
  exact ⟨e ∘ g,e.surjective.comp hg⟩

def hit (B : Finset (Family A)) (x : ℕ) (q : A → ℕ) : Prop :=
  ∃ R∈B, cuts R (x:ℚ) (fun j => (q j:ℚ))

lemma bill_large {M t x w : ℕ} {a : A → ℕ}
    (mp : 0< M) (bad : M*rad (supportCost x w a)^t < w^t) :
    log (M:ℝ) ≤ t*bill x w a := by
  have rp : 0< rad (supportCost x w a) := Nat.radical_pos _
  have h := log_le_nat (by positivity) bad.le
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at h
  unfold bill
  linarith

theorem finite_affine (P Q : MvPolynomial A ℕ) {t : ℕ} (tp : 0< t) :
    ∃ B : Finset (Family A), ∃ b : ℕ, ∀ M> b, ∀ (x s y w : ℕ) (a : A → ℕ),
      s=MvPolynomial.eval a P → y=s*x+MvPolynomial.eval a Q →
      Marked x s y w a → x≤ M → (∀ j, a j≤ M) →
      w^t ≤ M*rad (supportCost x w a)^t ∨ hit B x a := by
  obtain ⟨f,hf⟩ := enumerate A
  by_contra! fail
  choose M hi X S Y W q ps py g hX hq bad no using
    fun i : ℕ => fail ((Finset.range (i+1)).image f) i
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have tM : Tendsto M u atTop := tendsto_atTop_mono (fun i => (hi i).le) tl
  have hl : Tendsto (fun i => log (M i:ℝ)) u atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tM)
  have avoid (R : Family A) : ∀ᶠ i in u, ¬cuts R (X i:ℚ) (fun j => (q i j:ℚ)) := by
    obtain ⟨j,rfl⟩ := hf R
    filter_upwards [tl.eventually (eventually_ge_atTop j)] with i ji v
    exact no i ⟨f j,Finset.mem_image_of_mem _ (Finset.mem_range.mpr
      (Nat.lt_succ_of_le ji)),v⟩
  have tiny := limit_affine hl P Q ps py g
    (fun i => log_le_nat (g i).xp (hX i))
    (fun i j => log_le_nat ((g i).qp j) (hq i j)) avoid
  have z := tiny.mul hl (by positivity : 0≤ (t:ℝ))
  obtain ⟨i,li,lp⟩ := ((z (1/2) (by norm_num)).and (hl.eventually (eventually_gt_atTop 0))).exists
  have high := bill_large (show 0< M i by have := hi i; omega) (bad i)
  linarith

#print axioms enumerate
#print axioms finite_affine
end
end SigmaUltralog

/-! A marked divisor of a parametric affine form: uniform estimate with no cutoff and finitely many nondegenerate polynomial exceptions. -/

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

variable {A : Type} [Fintype A]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {X S Y W T : ℕ → ℕ} {q : ℕ → A → ℕ}


def pin (A : Type) (n : ℕ) : Family A :=
  (Polynomial.X : Polynomial (MvPolynomial A ℚ))-Polynomial.C (n : MvPolynomial A ℚ)

omit [Fintype A] in
lemma pin_cuts (x : ℕ) (q : A → ℚ) : cuts (pin A x) (x:ℚ) q := by
  have eq : specialize (pin A x) q=Polynomial.X-Polynomial.C (x:ℚ) := by
    rw [specialize,pin,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,map_natCast]
  rw [cuts,eq]
  exact ⟨Polynomial.X_sub_C_ne_zero (x:ℚ),by simp⟩

theorem affine (P Q : MvPolynomial A ℕ) {t : ℕ} (tp : 0< t) :
    ∃ B : Finset (Family A), ∀ (M x s y w : ℕ) (a : A → ℕ),
      s=MvPolynomial.eval a P → y=s*x+MvPolynomial.eval a Q →
      Marked x s y w a → x≤ M → (∀ j, a j≤ M) →
      w^t ≤ M*rad (supportCost x w a)^t ∨ hit B x a := by
  obtain ⟨F,b,h⟩ := finite_affine P Q tp
  refine ⟨F ∪ (Finset.range (b+1)).image (pin A),?_⟩
  intro M x s y w a ps py g hx ha
  by_cases big : b< M
  · rcases h M big x s y w a ps py g hx ha with small|⟨R,r,cut⟩
    · exact Or.inl small
    exact Or.inr ⟨R,Finset.mem_union_left _ r,cut⟩
  exact Or.inr ⟨pin A x,Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))),pin_cuts _ _⟩

#print axioms affine
end
end SigmaUltralog

/-! Bounded depth arithmetic on input parameters, including exact division, with unrestricted intermediate values. -/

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

variable {A : Type} {v : A → ℕ} {d D x y z : ℕ}

def Built (v : A → ℕ) : ℕ → ℕ → Prop
  | 0, n => n=0 ∨ n=1 ∨ ∃ j, n=v j
  | h+1, n => ∃ p q, Built v h p ∧ Built v h q ∧
      (n=p+q ∨ n=p*q ∨ n+q=p ∨ (0< q ∧ n*q=p))

lemma Built.zero (v : A → ℕ) (d : ℕ) : Built v d 0 := by
  induction d with
  | zero => exact Or.inl rfl
  | succ d ih => exact ⟨0,0,ih,ih,Or.inl rfl⟩

lemma Built.up (h : Built v d x) : Built v (d+1) x :=
  ⟨x,0,h,.zero _ _,Or.inl rfl⟩

lemma Built.extend (h : Built v d x) (le : d≤ D) : Built v D x := by
  induction D,le using Nat.le_induction with
  | base => exact h
  | succ i _ ih => exact ih.up

lemma Built.one (v : A → ℕ) (d : ℕ) : Built v d 1 :=
  Built.extend (d:=0) (v:=v) (x:=1) (Or.inr (Or.inl rfl)) (Nat.zero_le _)

lemma Built.input (v : A → ℕ) (d : ℕ) (j : A) : Built v d (v j) :=
  Built.extend (d:=0) (v:=v) (x:=v j) (Or.inr (Or.inr ⟨j,rfl⟩)) (Nat.zero_le _)

lemma Built.add (h : Built v d x) (g : Built v d y) : Built v (d+1) (x+y) :=
  ⟨x,y,h,g,Or.inl rfl⟩

lemma Built.mul (h : Built v d x) (g : Built v d y) : Built v (d+1) (x*y) :=
  ⟨x,y,h,g,Or.inr (Or.inl rfl)⟩

lemma Built.sub (h : Built v d x) (g : Built v d y) (le : y≤ x) : Built v (d+1) (x-y) :=
  ⟨x,y,h,g,Or.inr (Or.inr (Or.inl (Nat.sub_add_cancel le)))⟩

lemma Built.div (h : Built v d x) (g : Built v d y) (pos : 0< y) (eq : z*y=x) :
    Built v (d+1) z :=
  ⟨x,y,h,g,Or.inr (Or.inr (Or.inr ⟨pos,eq⟩))⟩

lemma Built.prod {I : Type} (s : Finset I) (f : I → ℕ) (hf : ∀ i∈s, Built v d (f i)) :
    Built v (d+s.card) (∏ i∈s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Built.one v d
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,← Nat.add_assoc]
    exact ((hf i (Finset.mem_insert_self ..)).extend (Nat.le_add_right ..)).mul
      (ih (fun j hj => hf _ (Finset.mem_insert_of_mem hj)))

#print axioms Built.div
#print axioms Built.prod
end
end SigmaUltralog

/-! On an ultrafilter, all bounded-depth arithmetic outputs belong to the field generated by their parameters. -/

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

variable {A : Type} [Fintype A]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {X S Y W T : ℕ → ℕ} {q : ℕ → A → ℕ}


lemma N_eq (h : ∀ᶠ i in u, X i=S i) : N u X=N u S := by
  apply mk_eq_mk.mpr
  filter_upwards [h] with i hi
  exact congrArg (fun n : ℕ => (n:ℚ)) hi

lemma Built.mem {d : ℕ} (h : ∀ i, Built (q i) d (X i)) :
    N u X ∈ IntermediateField.adjoin ℚ (Set.range (Z u q)) := by
  induction d generalizing X with
  | zero =>
    have e : ∀ᶠ i in u, X i=0 ∨ X i=1 ∨ ∃ j, X i=q i j := .of_forall h
    rcases Ultrafilter.eventually_or.mp e with a|a
    · have eq : N u X=0 := mk_eq_zero.mpr (a.mono fun i hi => by
        change (X i:ℚ)=0; rw [hi,Nat.cast_zero])
      rw [eq]
      exact zero_mem _
    rcases Ultrafilter.eventually_or.mp a with z|z
    · have eq : N u X=1 := by
        rw [N,← map_one (liftQ u)]
        apply mk_eq_mk.mpr
        filter_upwards [z] with i hi
        change (X i:ℚ)=1
        rw [hi,Nat.cast_one]
      rw [eq]
      exact one_mem _
    obtain ⟨j,t⟩ := Ultrafilter.eventually_exists_iff.mp z
    rw [N_eq t]
    exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)
  | succ d ih =>
    simp only [Built] at h
    choose f g hf hg r using h
    have a := ih hf
    have b := ih hg
    rcases (Ultrafilter.eventually_or (f:=u)).mp (.of_forall r) with p|p
    · rw [N_eq p,N_add]
      exact add_mem a b
    rcases Ultrafilter.eventually_or.mp p with m|m
    · rw [N_eq m,N_mul]
      exact mul_mem a b
    rcases Ultrafilter.eventually_or.mp m with v|v
    · have e := N_eq (X:=fun i => X i+g i) v
      rw [N_add] at e
      rw [eq_sub_of_add_eq e]
      exact sub_mem a b
    have nz : N u g≠0 := mk_ne_zero.mpr (v.mono fun i hi => by
      change (g i:ℚ)≠0
      exact_mod_cast hi.1.ne')
    have e := N_eq (X:=fun i => X i*g i) (S:=f) (v.mono fun i hi => hi.2)
    rw [N_mul] at e
    rw [(eq_div_iff nz).mpr e]
    exact div_mem a b

lemma Built.represent {K : Type} [Field K] [CharZero K]
    (φ : K →+* U u) (a : A → K) (ea : ∀ j, φ (a j)=Z u q j)
    {d : ℕ} (h : ∀ i, Built (q i) d (X i)) :
    ∃ s ∈ IntermediateField.adjoin ℚ (Set.range a), φ s=N u X := by
  apply (IntermediateField.mem_map _ (f:=φ.toRatAlgHom)).mp
  rw [IntermediateField.adjoin_map,← Set.range_comp]
  have eq : φ.toRatAlgHom ∘ a=Z u q := funext ea
  rw [eq]
  exact Built.mem h

#print axioms Built.mem
#print axioms Built.represent
end
end SigmaUltralog

/-! The two affine charts work over the entire field of parameters. -/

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

variable {A I K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {φ : K →+* U u} {z : K} {a : A → K} {m : I → A}
variable {b : Basis (Option I) K Ω[K⁄ℚ]}

variable [Fintype A] [Fintype I] [DecidableEq I]
variable {X S Y W T : ℕ → ℕ} {q : ℕ → A → ℕ}
omit [Fintype A] in
lemma field_deriv (r : Frame z a m b) {s : K}
    (hs : s∈IntermediateField.adjoin ℚ (Set.range a)) :
    column b (D ℚ K s)=0 := by
  have le : dSpan ℚ (Set.range a) ≤ LinearMap.ker (column b) := by
    rw [←r.spans,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact column_param b i
  exact le (mem_dSpan.mpr (IntermediateField.le_acl _ hs))

omit [Fintype A] in
lemma field_jac (r : Frame z a m b) {s c : K} (ps : s∈IntermediateField.adjoin ℚ (Set.range a))
    (pc : c∈IntermediateField.adjoin ℚ (Set.range a)) {y : K} (py : y=s*z+c) (j : Bool) :
    side (1/z) (s/y) j =
      b.det (fun l => dlog ℚ (chart a m (side z y j) l)) := by
  rw [r.jac]
  cases j with
  | false => rw [side,side,r.dy]
  | true =>
    rw [side,side,py,map_add,map_add,field_deriv r pc,Derivation.leibniz,map_add,
      map_smul,map_smul,r.dy,field_deriv r ps,smul_eq_mul,mul_one,smul_zero,add_zero,add_zero]

theorem compare_field [Algebra.EssFiniteType ℚ K] (model : Model H φ)
    (r : Frame z a m b) {s c : K} (ps : s∈IntermediateField.adjoin ℚ (Set.range a))
    (pc : c∈IntermediateField.adjoin ℚ (Set.range a)) {y : K} (py : y=s*z+c)
    (g : ∀ i, Marked (X i) (S i) (Y i) (W i) (q i))
    (ex : φ z=N u X) (es : φ s=N u S) (ey : φ y=N u Y)
    (ea : ∀ j, φ (a j)=Z u q j) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in u, bill (X i) (W i) (q i) ≤ charge ℚ ℚ + ε*H i := by
  let f (k : Bool) := chart a m (side z y k)
  let J := side (1/z) (s/y)
  have xn : z≠0 := (map_ne_zero φ).mp (ex ▸ N_ne u fun i => (g i).xp)
  have sn : s≠0 := (map_ne_zero φ).mp (es ▸ N_ne u fun i => (g i).sp)
  have yn : y≠0 := (map_ne_zero φ).mp (ey ▸ N_ne u fun i => (g i).yp)
  have hf (k l) : f k l≠0 := by
    cases l with
    | none => cases k
              · exact xn
              exact yn
    | some l => exact r.nz l
  have hj (k) : J k≠0 := by
    cases k
    · exact div_ne_zero one_ne_zero xn
    exact div_ne_zero sn yn
  have ht := fun z => mem_bddHeight.mp (model.ht z)
  have hd : ∃ l : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ l := ⟨_,fun _ => le_rfl⟩
  have bound := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd model.lim (cheap_Q model.lim) ht b f hf J (field_jac r ps pc py) hj he
  have ev : ∀ᶠ i in u, ∀ k, slopes (X i) (S i) (Y i) k=(φ (J k)).rep i :=
    eventually_all.mpr fun j => mk_eq_iff.mp (pair_transport ex es ey j).symm
  have ef : ∀ᶠ i in u, ∀ k l, marks (X i) (Y i) (q i) m k l=(φ (f k l)).rep i := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro l
    cases l with
    | none =>
      cases k
      · exact mk_eq_iff.mp ex.symm
      exact mk_eq_iff.mp ey.symm
    | some l => exact mk_eq_iff.mp (ea (m l)).symm
  filter_upwards [ev,ef,bound] with i aj ax h
  apply (g i).bound m
  intro sel
  simpa only [←aj,←ax] using h sel

#print axioms field_jac
#print axioms compare_field
end
end SigmaUltralog

/-! A finite exceptional family for all coefficients computed at any fixed arithmetic depth, including exact divisions. -/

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

variable {A : Type} [Fintype A]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {X S Y W T : ℕ → ℕ} {q : ℕ → A → ℕ}

theorem limit_built (hl : Tendsto H u atTop) {d : ℕ}
    (ps : ∀ i, Built (q i) d (S i)) (pt : ∀ i, Built (q i) d (T i))
    (py : ∀ i, Y i=S i*X i+T i)
    (g : ∀ i, Marked (X i) (S i) (Y i) (W i) (q i))
    (hX : ∀ i, log (X i:ℝ)≤ H i)
    (hq : ∀ i j, log (q i j:ℝ)≤ H i)
    (avoid : ∀ R : Family A, ∀ᶠ i in u, ¬cuts R (X i:ℚ) (fun j => (q i j:ℚ))) :
    Tiny u H (fun i => bill (X i) (W i) (q i)) := by
  obtain ⟨K,f,cz,fg,φ,z,a,ex,ea,model,gen⟩ := makeModel hl (N u X) (Z u q)
    (bounded_input hl (fun i => (g i).xp) hX)
    (fun j => bounded_input hl (X:=fun i => q i j) (fun i => (g i).qp j) (fun i => hq i j))
  obtain ⟨I,fi,m,b,r⟩ := frame z a (independent_input φ z a X q ex ea avoid) gen
  obtain ⟨s,hs,es⟩ := Built.represent φ a ea ps
  obtain ⟨c,hc,ec⟩ := Built.represent φ a ea pt
  have ey : φ (s*z+c)=N u Y := by
    rw [map_add,map_mul,es,ex,ec,←N_mul,←N_add]
    exact congrArg (N u) (funext fun i => (py i).symm)
  intro ε he
  have h : 0< ε/2 := by positivity
  have v := compare_field model r hs hc rfl g ex es ey ea h
  filter_upwards [v,(Tiny.const hl (charge ℚ ℚ)) _ h] with i hv hi
  linarith


theorem finite_built (A : Type) [Fintype A] (d : ℕ) {t : ℕ} (tp : 0< t) :
    ∃ B : Finset (Family A), ∃ b : ℕ, ∀ M> b, ∀ (x s c y w : ℕ) (a : A → ℕ),
      Built a d s → Built a d c → y=s*x+c →
      Marked x s y w a → x≤ M → (∀ j, a j≤ M) →
      w^t ≤ M*rad (supportCost x w a)^t ∨ hit B x a := by
  obtain ⟨f,hf⟩ := enumerate A
  by_contra! fail
  choose M hi X S T Y W q ps pt py g hX hq bad no using
    fun i : ℕ => fail ((Finset.range (i+1)).image f) i
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have tM : Tendsto M u atTop := tendsto_atTop_mono (fun i => (hi i).le) tl
  have hl : Tendsto (fun i => log (M i:ℝ)) u atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tM)
  have avoid (R : Family A) : ∀ᶠ i in u, ¬cuts R (X i:ℚ) (fun j => (q i j:ℚ)) := by
    obtain ⟨j,rfl⟩ := hf R
    filter_upwards [tl.eventually (eventually_ge_atTop j)] with i ji v
    exact no i ⟨f j,Finset.mem_image_of_mem _ (Finset.mem_range.mpr
      (Nat.lt_succ_of_le ji)),v⟩
  have tiny := limit_built hl ps pt py g
    (fun i => log_le_nat (g i).xp (hX i))
    (fun i j => log_le_nat ((g i).qp j) (hq i j)) avoid
  have z := tiny.mul hl (by positivity : 0≤ (t:ℝ))
  obtain ⟨i,li,lp⟩ := ((z (1/2) (by norm_num)).and (hl.eventually (eventually_gt_atTop 0))).exists
  have high := bill_large (show 0< M i by have := hi i; omega) (bad i)
  linarith


theorem built_affine (A : Type) [Fintype A] (d : ℕ) {t : ℕ} (tp : 0< t) :
    ∃ B : Finset (Family A), ∀ (M x s c y w : ℕ) (a : A → ℕ),
      Built a d s → Built a d c → y=s*x+c →
      Marked x s y w a → x≤ M → (∀ j, a j≤ M) →
      w^t ≤ M*rad (supportCost x w a)^t ∨ hit B x a := by
  obtain ⟨F,b,h⟩ := finite_built A d tp
  refine ⟨F ∪ (Finset.range (b+1)).image (pin A),?_⟩
  intro M x s c y w a ps pt py g hx ha
  by_cases big : b< M
  · rcases h M big x s c y w a ps pt py g hx ha with small|⟨R,r,cut⟩
    · exact Or.inl small
    exact Or.inr ⟨R,Finset.mem_union_left _ r,cut⟩
  exact Or.inr ⟨pin A x,Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))),pin_cuts _ _⟩

#print axioms limit_built
#print axioms built_affine
end
end SigmaUltralog

/-! Composing a finite multiplicative block with one distinguished simple prime at each step. -/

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

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {A : Type} {v : A → ℕ} {c s p : ℕ → ℕ}
variable {k d M w : ℕ}

def downstream (c : ℕ → ℕ) (k : ℕ) := ∏ i∈range k, c (i+1)

def source (s : ℕ → ℕ) (k : ℕ) := ∏ i∈range k, s i

structure Piece (v : A → ℕ) (d k : ℕ) (p c s : ℕ → ℕ) : Prop where
  sp : ∀ i< k, 0< s i
  cm : ∀ i< k, Built v d (c i)
  sm : ∀ i< k, Built v d (s i)
  eq : ∀ i< k, c (i+1)*p (i+1)+1=s i*(p i+1)

lemma Piece.short (h : Piece v d (k+1) p c s) : Piece v d k p c s :=
  ⟨fun i hi => h.sp i (by omega),fun i hi => h.cm i (by omega),
    fun i hi => h.sm i (by omega),fun i hi => h.eq i (by omega)⟩

lemma Piece.constant (h : Piece v d (k+1) p c s) :
    Built v (d+k) (downstream c k) := by
  have a := Built.prod (v:=v) (d:=d) (range k) (fun i => c (i+1))
    (fun i hi => h.cm (i+1) (Nat.succ_lt_succ (mem_range.mp hi)))
  rwa [card_range] at a

lemma Piece.linear (h : Piece v d k p c s) :
    ∃ C : ℕ, Built v (d+3*k) C ∧ downstream c k*p k=source s k*p 0+C := by
  induction k with
  | zero => exact ⟨0,.zero _ _,by simp [downstream,source]⟩
  | succ k ih =>
    obtain ⟨C,g,e⟩ := ih h.short
    have sk := h.sm k (Nat.lt_succ_self _)
    have z := sk.sub (.one _ _) (h.sp k (Nat.lt_succ_self _))
    refine ⟨s k*C+downstream c k*(s k-1),?_,?_⟩
    · have r := (sk.extend (by omega : d≤ d+3*k+1)).mul (g.extend (by omega))
      have t := (h.constant.extend (by omega : d+k≤ d+3*k+1)).mul (z.extend (by omega))
      convert r.add t using 1
    have edge : c (k+1)*p (k+1)=s k*p k+(s k-1) := by
      have w := h.eq k (Nat.lt_succ_self _)
      rw [mul_add,mul_one] at w
      have := h.sp k (Nat.lt_succ_self _)
      omega
    have hd : downstream c (k+1)=downstream c k*c (k+1) := prod_range_succ ..
    have hs : source s (k+1)=source s k*s k := prod_range_succ ..
    rw [hd,hs,mul_assoc,edge,mul_add,mul_left_comm (downstream c k) (s k),e]
    ring

#print axioms Piece.linear
end
end SigmaUltralog

/-! A radical bound for the entire block with a single exceptional algebraic condition. -/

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

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {A : Type} {v : A → ℕ} {c s p : ℕ → ℕ}
variable {k d M w : ℕ}

lemma Piece.pos (h : Piece v d k p c s) : 0< source s k :=
  prod_pos fun i hi => h.sp i (mem_range.mp hi)

lemma Piece.slope (h : Piece v d k p c s) : Built v (d+3*k) (source s k) := by
  have a := Built.prod (v:=v) (d:=d) (range k) s
    (fun i hi => h.sm i (mem_range.mp hi))
  rw [card_range] at a
  exact a.extend (by omega)

theorem word_bound (A : Type) [Fintype A] (d k : ℕ) {t : ℕ} (tp : 0< t) :
    ∃ B : Finset (Family A), ∀ (M w : ℕ) (v : A → ℕ) (p c s : ℕ → ℕ),
      Piece v d k p c s → 0< p 0 → (∀ j, 0< v j) →
      w ∣ downstream c k*p k → w.Coprime (source s k*p 0) →
      p 0≤ M → (∀ j, v j≤ M) →
      w^t ≤ M*rad (supportCost (p 0) w v)^t ∨ hit B (p 0) v := by
  obtain ⟨B,z⟩ := built_affine A (d+3*k) tp
  refine ⟨B,?_⟩
  intro M w v p c s h hp hv dv co hx ht
  obtain ⟨C,g,e⟩ := h.linear
  have hpos : 0< downstream c k*p k := by
    rw [e]
    exact Nat.add_pos_left (Nat.mul_pos h.pos hp) _
  exact z M (p 0) _ _ _ w v h.slope g e ⟨hp,h.pos,hpos,hv,dv,co⟩ hx ht

#print axioms word_bound
end
end SigmaUltralog

/-! Primes congruent to two modulo three never divide the third cyclotomic polynomial. -/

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

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def phi3 (n : ℕ) := n^2+n+1

lemma phi3_sigma {q : ℕ} (pr : q.Prime) : σ 1 (q^2)=phi3 q := by
  rw [sigma_one_apply_prime_pow pr]
  simp [sum_range_succ,phi3]
  ring

lemma phi3_clean {r : ℕ} (pr : r.Prime) (rem : r%3=2) (q : ℕ) :
    r.Coprime (phi3 q) := by
  apply pr.coprime_iff_not_dvd.mpr
  intro g
  have h := Nat.modEq_zero_iff_dvd.mpr g
  have h3 : q^3 ≡ 1 [MOD r] := by
    have a := (h.mul_right q).add (Nat.ModEq.refl 1)
    have b : phi3 q*q+1=q^3+phi3 q := by unfold phi3; ring
    rw [b,zero_mul,zero_add] at a
    exact h.add_right_cancel (by simpa using a : q^3+phi3 q ≡ 1+0 [MOD r])
  have cp : q.Coprime r := by
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    intro e
    have z := Nat.modEq_zero_iff_dvd.mp (h3.symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_pow e (by decide : 3≠0))))
    exact pr.not_dvd_one z
  have h1 := Nat.ModEq.pow_card_sub_one_eq_one pr cp
  rw [show r-1=3*(r/3)+1 by omega,pow_succ,pow_mul] at h1
  have e := ((h3.pow (r/3)).mul_right q).symm.trans h1
  rw [one_pow,one_mul] at e
  have z : 1^2+1+1 ≡ 0 [MOD r] :=
    (((e.pow 2).add e).add (Nat.ModEq.refl 1)).symm.trans h
  have dv : r ∣ 3 := Nat.modEq_zero_iff_dvd.mp z
  have := (Nat.dvd_prime Nat.prime_three).mp dv
  have := pr.one_lt
  omega

#print axioms phi3_sigma
#print axioms phi3_clean
end
end SigmaUltralog

/-! One copy of each square root suffices in the radical, even with repeated primes. -/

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

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {A : Type} [Fintype A] {v : A → ℕ}
variable {x Q w D t M : ℕ}

lemma rad_cover (xp : 0< x) (qp : 0< Q) (hw : w ∣ Q^2) (hv : ∀ j, v j ∣ Q^2) :
    rad (supportCost x w v) ∣ x*Q := by
  have pos := mul_pos xp qp
  rw [rad,Nat.radical_dvd_iff pos.ne']
  intro q hq
  have pr := Nat.prime_of_mem_primeFactors hq
  apply Nat.mem_primeFactors.mpr
  refine ⟨pr,?_,pos.ne'⟩
  rcases pr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with h|h
  · exact dvd_mul_of_dvd_right (pr.dvd_of_dvd_pow (h.trans hw)) _
  rcases pr.dvd_mul.mp h with hx|h
  · exact dvd_mul_of_dvd_left hx _
  obtain ⟨i,_,dvd⟩ := (pr.prime.dvd_finsetProd_iff _).mp h
  exact dvd_mul_of_dvd_right (pr.dvd_of_dvd_pow (dvd.trans (hv i))) _

lemma rad_cancel {a : ℕ} (xp : 0< x) (ap : 0< a) (dp : 0< D)
    (hv : ∀ j, v j ∣ (a*D)^2)
    (le : (D^2)^t ≤ M*rad (supportCost x (D^2) v)^t) :
    (a*D)^t ≤ M*(x*a^2)^t := by
  have h := rad_cover xp (Nat.mul_pos ap dp) (pow_dvd_pow_of_dvd (dvd_mul_left D a) 2) hv
  have b := le.trans (Nat.mul_le_mul_left M
    (Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity) h) t))
  have r : D^t ≤ M*(x*a)^t := by
    apply Nat.le_of_mul_le_mul_right _ (show 0< D^t by positivity)
    simpa only [pow_two,mul_pow,mul_assoc] using b
  calc
    _ = a^t*D^t := mul_pow _ _ _
    _ ≤ a^t*(M*(x*a)^t) := Nat.mul_le_mul_left _ r
    _ = _ := by rw [pow_two,mul_pow,mul_pow]; ring

#print axioms rad_cover
#print axioms rad_cancel
end
end SigmaUltralog

/-! Exact sigma rows with a movable prime square and a distinguished prime of exponent one. -/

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

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {p q : ℕ → ℕ} {k M t : ℕ}

structure SquareBlock (k : ℕ) (p q : ℕ → ℕ) : Prop where
  pp : ∀ i≤ k, (p i).Prime
  pm : p 0%3=1
  qp : ∀ i≤ k, (q i).Prime
  qm : ∀ i, 0< i → i≤ k → q i%3=2
  cp : ∀ i< k, (p i).Coprime (q i)
  step : ∀ i< k, q (i+1)^2*p (i+1)+1=σ 1 (q i^2*p i)

def roots (q : ℕ → ℕ) (k : ℕ) (i : Fin k) := q i.val

lemma SquareBlock.word (h : SquareBlock k p q) :
    Piece (roots q k) 3 k p (fun i => q i^2) (fun i => phi3 (q i)) := by
  have t (i) (hi : i< k) : Built (roots q k) 0 (q i) :=
    Built.input _ _ (⟨i,hi⟩ : Fin k)
  refine ⟨fun i _ => Nat.succ_pos _,?_,?_,?_⟩
  · intro i hi
    rw [pow_two]
    exact ((t i hi).mul (t i hi)).up.up
  · intro i hi
    rw [phi3,pow_two]
    have a := t i hi
    exact ((a.mul a).add a.up).add (.one _ _)
  intro i hi
  rw [h.step i hi,isMultiplicative_sigma.map_mul_of_coprime ((h.cp i hi).symm.pow_left _),
    phi3_sigma (h.qp i hi.le),show σ 1 (p i)=p i+1 from by
      simpa [sum_range_succ,add_comm] using (show σ 1 (p i^1)=∑ j∈range (1+1),p i^j from
        sigma_one_apply_prime_pow (h.pp i hi.le))]

lemma SquareBlock.clean (h : SquareBlock k p q) :
    (downstream q k ^2).Coprime (source (fun i => phi3 (q i)) k*p 0) := by
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.prod_left
  intro i hi
  have l : i+1≤ k := mem_range.mp hi
  have a := h.qp _ l
  have b := h.qm _ (Nat.succ_pos _) l
  apply Nat.Coprime.mul_right
  · exact Nat.Coprime.prod_right fun j _ => phi3_clean a b (q j)
  apply (Nat.coprime_primes a (h.pp 0 (Nat.zero_le _))).mpr
  intro e
  rw [e,h.pm] at b
  contradiction

#print axioms SquareBlock.word
#print axioms SquareBlock.clean
end
end SigmaUltralog

/-! A finite algebraic alternative for an unrestricted sequence of prime square cofactors. -/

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

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {p q : ℕ → ℕ} {k M t : ℕ}

lemma range_shift (q : ℕ → ℕ) (k : ℕ) :
    (∏ i∈range (k+1), q i)=q 0*downstream q k := by
  rw [prod_range_succ',downstream]
  ac_rfl

lemma range_factor (q : ℕ → ℕ) (k : ℕ) (j : Fin k) :
    q j.val ∣ q 0*downstream q k := by
  rw [←range_shift]
  exact dvd_prod_of_mem q (mem_range.mpr (by omega))

theorem square_bound (k : ℕ) (tp : 0< t) :
    ∃ B : Finset (Family (Fin k)), ∀ (M : ℕ) (p q : ℕ → ℕ),
      SquareBlock k p q → p 0≤ M → (∀ i< k, q i≤ M) →
      (∏ i∈range (k+1), q i)^t ≤ M*(q 0^2*p 0)^t ∨ hit B (p 0) (roots q k) := by
  obtain ⟨B,a⟩ := word_bound (Fin k) 3 k tp
  refine ⟨B,?_⟩
  intro M p q h hm hq
  have r : downstream (fun i => q i^2) k=downstream q k^2 := by
    simp only [downstream,prod_pow]
  have b := a M (downstream q k^2) (roots q k) p _ _ h.word (h.pp _ (Nat.zero_le _)).pos
    (fun i => (h.qp _ i.isLt.le).pos) (by rw [r]; exact dvd_mul_right _ _) h.clean hm
    (fun i => hq i i.isLt)
  apply b.imp_left
  have dp : 0< downstream q k := prod_pos fun i hi => (h.qp _ (mem_range.mp hi)).pos
  rw [range_shift,mul_comm (q 0^2)]
  exact rad_cancel (h.pp _ (Nat.zero_le _)).pos (h.qp _ (Nat.zero_le _)).pos dp
    (fun i => (range_factor q k i).trans (dvd_pow (dvd_refl _) (by decide : 2≠0)))

#print axioms square_bound
end
end SigmaUltralog

/-! Congruences and uniform growth forced by prime-square rows of the odd system. -/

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

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {p q : ℕ → ℕ} {k M t : ℕ}

structure Rows (l : ℕ) (p q : ℕ → ℕ) : Prop where
  pp : ∀ i< l, (p i).Prime
  pm : ∀ i≤ l, p i%3=1
  qp : ∀ i< l, (q i).Prime
  cp : ∀ i< l, (p i).Coprime (q i)
  step : ∀ i< l, q (i+1)^2*p (i+1)+1=σ 1 (q i^2*p i)

def entry (p q : ℕ → ℕ) (i : ℕ) := q i^2*p i

lemma Rows.arrow (h : Rows k p q) {i} (hi : i< k) :
    entry p q (i+1)+1=phi3 (q i)*(p i+1) := by
  rw [entry,h.step i hi,isMultiplicative_sigma.map_mul_of_coprime ((h.cp i hi).symm.pow_left _),
    phi3_sigma (h.qp i hi),show σ 1 (p i)=p i+1 from by
      simpa [sum_range_succ,add_comm] using (show σ 1 (p i^1)=∑ j∈range (1+1),p i^j from
        sigma_one_apply_prime_pow (h.pp i hi))]

lemma Rows.avoid (h : Rows k p q) {i} (hi : i< k) : phi3 (q i)%3≠0 ∧ q i%3≠1 := by
  have a := congrArg (·%3) (h.arrow hi)
  change (q (i+1)^2*p (i+1)+1)%3= _ at a
  rw [Nat.add_mod,Nat.mul_mod,h.pm _ hi,Nat.pow_mod,Nat.mul_mod (phi3 _)] at a
  have b : phi3 (q i)%3≠0 := by
    intro z
    rw [z,zero_mul,Nat.zero_mod] at a
    have l := Nat.mod_lt (q (i+1)) (by decide : 0<3)
    interval_cases v : q (i+1)%3 <;> norm_num [v] at a
  refine ⟨b,fun z => b ?_⟩
  rw [phi3,Nat.add_mod,Nat.add_mod (q i^2),Nat.pow_mod,z]

lemma Rows.growth (h : Rows k p q) {i} (hi : i< k) :
    entry p q i< entry p q (i+1) ∧ entry p q (i+1)≤6*entry p q i := by
  have a := h.arrow hi
  have qp := (h.qp i hi).pos
  have pp := (h.pp i hi).pos
  have l : phi3 (q i) ≤ 3*q i^2 := by unfold phi3; nlinarith
  have u := Nat.mul_le_mul l (show p i+1≤2*p i by omega)
  unfold entry at *
  constructor
  · unfold phi3 at a
    nlinarith
  nlinarith

#print axioms Rows.avoid
#print axioms Rows.growth
end
end SigmaUltralog

/-! Removing the residue restrictions on the square roots, including the prime three. -/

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

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {p q : ℕ → ℕ} {k M t : ℕ}

lemma Rows.factors (h : Rows (k+1) p q) {i} (hi : i≤ k) :
    p i≤ entry p q i ∧ q i≤ entry p q i := by
  have a := (h.qp i (Nat.lt_succ_of_le hi)).pos
  have b := (h.pp i (Nat.lt_succ_of_le hi)).pos
  exact ⟨Nat.le_mul_of_pos_left _ (pow_pos a 2),
    (Nat.le_self_pow (by decide : 2≠0) _).trans (Nat.le_mul_of_pos_right _ b)⟩

lemma Rows.sizes (h : Rows (k+1) p q) {i} (hi : i≤ k) :
    entry p q 0≤ entry p q i ∧ entry p q i≤6^i*entry p q 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨c,d⟩ := h.growth (show i< k+1 by omega)
    refine ⟨a.trans c.le,d.trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left _ b

lemma Rows.clean (h : Rows (k+1) p q) :
    (downstream q k ^2).Coprime (source (fun i => phi3 (q i)) k*p 0) := by
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.prod_left
  intro i hi
  have l : i+1≤ k := mem_range.mp hi
  have u := Nat.lt_succ_of_le l
  have a := h.qp _ u
  have b := (h.avoid u).2
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.prod_right
    intro j hj
    by_cases z : q (i+1)%3=0
    · have eq := (Nat.dvd_prime a).mp (Nat.dvd_of_mod_eq_zero z)
      have r : q (i+1)=3 := by omega
      rw [r]
      exact Nat.prime_three.coprime_iff_not_dvd.mpr
        (fun d => (h.avoid (show j< k+1 by have := mem_range.mp hj; omega)).1 (Nat.mod_eq_zero_of_dvd d))
    exact phi3_clean a (by omega) (q j)
  apply (Nat.coprime_primes a (h.pp 0 (by omega))).mpr
  intro e
  exact b (e ▸ h.pm 0 (Nat.zero_le _))

lemma Rows.word (h : Rows (k+1) p q) :
    Piece (roots q k) 3 k p (fun i => q i^2) (fun i => phi3 (q i)) := by
  have t (i) (hi : i< k) : Built (roots q k) 0 (q i) :=
    Built.input _ _ (⟨i,hi⟩ : Fin k)
  refine ⟨fun i _ => Nat.succ_pos _,?_,?_,fun i hi => h.arrow (hi.trans (Nat.lt_succ_self _))⟩
  · intro i hi
    rw [pow_two]
    exact ((t i hi).mul (t i hi)).up.up
  intro i hi
  rw [phi3,pow_two]
  have a := t i hi
  exact ((a.mul a).add a.up).add (.one _ _)

#print axioms Rows.sizes
#print axioms Rows.clean
#print axioms Rows.word
end
end SigmaUltralog

/-! The algebraic alternative with a bound that only uses the first term. -/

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

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {p q : ℕ → ℕ} {k M t : ℕ}

theorem rows_bound (k : ℕ) (tp : 0< t) :
    ∃ B : Finset (Family (Fin k)), ∀ (p q : ℕ → ℕ), Rows (k+1) p q →
      (∏ i∈range (k+1), q i)^t ≤ 6^k*entry p q 0*(entry p q 0)^t ∨
        hit B (p 0) (roots q k) := by
  obtain ⟨B,a⟩ := word_bound (Fin k) 3 k tp
  refine ⟨B,?_⟩
  intro p q h
  have z {i} (hi : i≤ k) : entry p q i ≤ 6^k*entry p q 0 :=
    (h.sizes hi).2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi))
  have xp := (h.pp 0 (Nat.zero_lt_succ _)).pos
  have qp := (h.qp 0 (Nat.zero_lt_succ _)).pos
  have r : downstream (fun i => q i^2) k=downstream q k^2 := by
    simp only [downstream,prod_pow]
  have b := a _ (downstream q k^2) (roots q k) p _ _ h.word xp
    (fun i => (h.qp _ (Nat.lt_succ_of_le i.isLt.le)).pos)
    (by rw [r]; exact dvd_mul_right _ _) h.clean
    ((h.factors (Nat.zero_le _)).1.trans (z (Nat.zero_le _)))
    (fun i => (h.factors i.isLt.le).2.trans (z i.isLt.le))
  apply b.imp_left
  have dp : 0< downstream q k := prod_pos fun i hi =>
    (h.qp _ (Nat.lt_succ_of_le (mem_range.mp hi))).pos
  rw [range_shift,show entry p q 0=p 0*q 0^2 by unfold entry; rw [mul_comm]]
  exact rad_cancel xp qp dp
    (fun i => (range_factor q k i).trans (dvd_pow (dvd_refl _) (by decide : 2≠0)))

#print axioms rows_bound
end
end SigmaUltralog

/-! An unconditional finite family when each square root is at least the kth root of its row. -/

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

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {p q : ℕ → ℕ} {k M t : ℕ}

lemma Rows.heavy (h : Rows (k+1) p q)
    (big : ∀ i≤ k, entry p q i≤ q i^k) :
    entry p q 0^(k+1)≤ (∏ i∈range (k+1), q i)^k := by
  rw [←prod_pow]
  calc
    _ = ∏ _∈range (k+1), entry p q 0 := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod
      intro i hi
      have l : i≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      exact (h.sizes l).1.trans (big i l)

lemma heavy_small {x y : ℕ} (xp : 0< x)
    (large : x^(k+1)≤ y^k) (small : y^(k*2)≤6^k*x*x^(k*2)) :
    x≤6^k := by
  have r := Nat.pow_le_pow_left large 2
  rw [←pow_mul,←pow_mul,show (k+1)*2=1+1+k*2 by omega,pow_add,pow_add x 1 1,pow_one] at r
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_right (r.trans small) (pow_pos xp _)) xp

theorem rows_force (kp : 0< k) :
    ∃ B : Finset (Family (Fin k)), ∀ (p q : ℕ → ℕ), Rows (k+1) p q →
      (∀ i≤ k, entry p q i≤ q i^k) → hit B (p 0) (roots q k) := by
  obtain ⟨B,a⟩ := rows_bound k (Nat.mul_pos kp (by decide : 0<2))
  refine ⟨B ∪ (range (6^k+1)).image (pin (Fin k)),?_⟩
  intro p q h big
  rcases a p q h with le|⟨r,hb,cut⟩
  · have l := (h.factors (Nat.zero_le k)).1
    have u := heavy_small ((h.pp 0 (Nat.zero_lt_succ _)).pos.trans_le l) (h.heavy big) le
    exact ⟨pin _ (p 0),mem_union_right _ (mem_image_of_mem _
      (mem_range.mpr (Nat.lt_succ_of_le (l.trans u)))),pin_cuts _ _⟩
  exact ⟨r,mem_union_left _ hb,cut⟩

#print axioms rows_force
end
end SigmaUltralog

/-! A common degree budget bounds the number of exceptional integers for each fixed parameter tuple. -/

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

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {A : Type}

def degreeCost (B : Finset (Family A)) := ∑ R∈B, R.natDegree

lemma hit_card (B : Finset (Family A)) (q : A → ℕ) (s : Finset ℕ)
    (h : ∀ x∈s, hit B x q) : s.card≤ degreeCost B := by
  let lists (R : Family A) := (specialize R (fun j => (q j:ℚ))).roots.toFinset
  have sub : Set.MapsTo (fun n : ℕ => (n:ℚ)) (↑s) (↑(B.biUnion lists)) := by
    intro x hx
    obtain ⟨R,hr,hn,he⟩ := h x hx
    exact mem_biUnion.mpr ⟨R,hr,Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hn).mpr he)⟩
  have a := card_le_card_of_injOn _ sub (Nat.cast_injective (R:=ℚ)).injOn
  refine a.trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro R _
  unfold lists
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)

theorem rows_fibers {k : ℕ} (kp : 0< k) :
    ∃ C : ℕ, ∀ (r : Fin k → ℕ) (s : Finset ℕ),
      (∀ x∈s, ∃ p q : ℕ → ℕ, Rows (k+1) p q ∧ (∀ i≤ k, entry p q i≤ q i^k) ∧
        p 0=x ∧ roots q k=r) → s.card≤ C := by
  obtain ⟨B,b⟩ := rows_force kp
  refine ⟨degreeCost B,?_⟩
  intro r s h
  apply hit_card B r
  intro x hx
  obtain ⟨p,q,a,e,rfl,rfl⟩ := h x hx
  exact b p q a e

#print axioms hit_card
#print axioms rows_fibers
end
end SigmaUltralog
