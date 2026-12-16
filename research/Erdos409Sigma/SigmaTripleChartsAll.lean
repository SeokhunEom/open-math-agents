import SigmaRelativeBudgetAll
import SigmaTripleDensityAll

/-! Local tests for scaled determinants specified by rational sequences. -/

namespace SigmaTripleCharts
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open ArithmeticJacobian hiding logdet
open SigmaGenericPair (variableAt)
open SigmaThreeMin (phi Step disjoint)

variable {I J : Type} {C : ℝ} {u : Ultrafilter ℕ} {g : U u}
variable {F : J → I → U u} {D : J → U u} {n d e : ℕ} {P : FinPlace ℚ}

def Pays (C : ℝ) (f : J → I → ℚ) (y : J → ℚ) :=
  ∀ v : Place ℚ,∃ j,-arch v C≤ log (v.abv (y j))-penalty v (f j)

lemma paid {C : ℕ → ℝ} [Finite J] [Finite I] {f : ℕ → J → I → ℚ} {y : ℕ → J → ℚ}
    (a : ∀ j i,liftQ u (fun n => f n j i)=F j i)
    (b : ∀ j,liftQ u (fun n => y n j)=g*D j)
    (p : ∀ᶠ n in u,Pays (C n) (f n) (y n)) : Paid C g F D := by
  have x := eventually_all.mpr fun j => eventually_all.mpr fun i => mk_eq_iff.mp (a j i)
  have z := eventually_all.mpr fun j => mk_eq_iff.mp (b j)
  have w := eventually_all.mpr fun j => SigmaRelativeBudget.rep_mul g (D j)
  filter_upwards [p,x,z,w] with n hn hx hz hw
  intro v
  obtain ⟨j,hj⟩ := hn v
  exact ⟨j,by simpa only [hz,hw,show f n j=(fun i => (F j i).rep n) from funext (hx j)] using hj⟩

lemma plus (P : FinPlace ℚ) (hd : 0< d) (he : 0< e) :
    ord P ((d*e:ℕ):ℤ)=ord P d+ord P e := by
  rw [Nat.cast_mul,ord.mul _ (by omega) (by omega)]

lemma divide (P : FinPlace ℚ) {a : ℚ} (hd : 0< d) (h : P.abv a=1) :
    log (P.abv (a/d))=ord P d := by
  have p := P.abv.pos (show (d:ℚ)≠0 by exact_mod_cast hd.ne')
  rw [map_div₀,h,Real.log_div one_ne_zero p.ne',Real.log_one,zero_sub,ord,Int.cast_natCast]

lemma tick (P : FinPlace ℚ) (hd : 0< d) (h : P.abv (d:ℚ)≠1) (f : I → ℚ) :
    penalty P.place f≤ ord P d :=
  (penalty_le ..).trans (ord.nonunit P (by omega) (by simpa only [Int.cast_natCast] using h))

lemma units (P : FinPlace ℚ) (hd : 0< d) (he : 0< e) (h : P.abv (d:ℚ)≠1)
    (c : d.Coprime e) : P.abv (e:ℚ)=1 :=
  SigmaRank.unit_nat (SigmaRank.ord_strict (z:=(d:ℤ)) (by omega)
    (by simpa only [Int.cast_natCast] using h)) he c

#print axioms paid
#print axioms plus
#print axioms divide
#print axioms tick
#print axioms units
end
end SigmaTripleCharts

/-! At finite places choose the first chart away from both square bases, then the appropriate square chart. -/

namespace SigmaTripleCharts
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open ArithmeticJacobian hiding logdet
open SigmaGenericPair (variableAt)
open SigmaThreeMin (phi Step disjoint)

variable {m q a r b z c C : ℕ} {P : FinPlace ℚ} {I : Type}

def chart {K : Type} [CommRing K] (q a r b z c : K) : Fin 3 → Fin 3 → K :=
  fun j => ![q,(![a,b,c*z^2] : Fin 3 → K) j,r]

def scale (q a r b z c : ℕ) : Fin 3 → ℚ :=
  ![((r*z:ℕ):ℚ)/(↑(q*a):ℚ),((z*phi q:ℕ):ℚ)/(↑(q*b*r):ℚ),
    ((phi q*phi r:ℕ):ℚ)/(↑(q*r*c*z):ℚ)]

lemma square_price (P : FinPlace ℚ) {d n : ℕ} (rd : 0< r) (dn : 0< d) (nn : 0< n)
    (e : P.abv (r:ℚ)≠1) (c : r.Coprime n) (f : I → ℚ) :
    penalty P.place f≤ log (P.abv ((n:ℚ)/(↑(d*r):ℚ))) := by
  rw [divide _ (Nat.mul_pos dn rd) (units P rd nn e c),plus P dn rd]
  exact (tick P rd e f).trans (le_add_of_nonneg_left (ord.nonneg ..))

lemma first_price (P : FinPlace ℚ) (q0 : 0< q) (a0 : 0< a) (h : P.abv (r:ℚ)=1)
    (e : P.abv (z:ℚ)=1) :
    penalty P.place ![(q:ℚ),(a:ℚ),(r:ℚ)]≤ log (P.abv (((r*z:ℕ):ℚ)/(↑(q*a):ℚ))) := by
  rw [divide _ (Nat.mul_pos q0 a0) (by rw [Nat.cast_mul,map_mul,h,e,one_mul]),plus P q0 a0]
  by_cases u : P.abv (q:ℚ)=1
  · by_cases v : P.abv (a:ℚ)=1
    · rw [penalty_of_unit]
      · exact add_nonneg (ord.nonneg ..) (ord.nonneg ..)
      intro i
      fin_cases i
      · exact u
      · exact v
      exact h
    exact (tick P a0 v _).trans (le_add_of_nonneg_left (ord.nonneg ..))
  exact (tick P q0 u _).trans (le_add_of_nonneg_right (ord.nonneg ..))

lemma finite (e : Step m q a r b) (s : Step m r b z c) (w : z%3=2)
    (P : FinPlace ℚ) :
    ∃ j,penalty P.place (chart (q:ℚ) a r b z c j)≤ log (P.abv (scale q a r b z c j)) := by
  have q0 := e.src.qp.pos
  have a0 := e.src.ap.pos
  have r0 := e.dst.qp.pos
  have b0 := e.dst.ap.pos
  have z0 := s.dst.qp.pos
  have c0 := s.dst.ap.pos
  have p0 : 0< phi q := Nat.succ_pos _
  have t0 : 0< phi r := Nat.succ_pos _
  by_cases u : P.abv (z:ℚ)=1
  · by_cases v : P.abv (r:ℚ)=1
    · exact ⟨0,first_price P q0 a0 v u⟩
    refine ⟨1,?_⟩
    change _≤ log (P.abv (((z*phi q:ℕ):ℚ)/(↑(q*b*r):ℚ)))
    have k : P.abv (((z*phi q:ℕ):ℚ))=1 := by
      rw [Nat.cast_mul,map_mul,u,one_mul,units P r0 p0 v e.unit_b.2.symm]
    rw [divide _ (by positivity) k,plus P (Nat.mul_pos q0 b0) r0]
    exact (tick P r0 v _).trans (le_add_of_nonneg_left (ord.nonneg ..))
  exact ⟨2,square_price P z0 (Nat.mul_pos (Nat.mul_pos q0 r0) c0) (Nat.mul_pos p0 t0) u
    ((disjoint s.dst.qp w q).mul_right s.unit_b.2.symm) _⟩

#print axioms square_price
#print axioms first_price
#print axioms finite
end
end SigmaTripleCharts

/-! At the infinite place only the first chart is needed. The two numerator factors exceed the running scale. -/

namespace SigmaTripleCharts
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open ArithmeticJacobian hiding logdet
open SigmaGenericPair (variableAt)
open SigmaThreeMin (phi Step disjoint)

variable {m q a r b z c C : ℕ} {P : FinPlace ℚ} {I : Type}

lemma infinite {x : ℚ} {D : ℝ} (h : 0< D) (g : 1≤ D*(x:ℝ))
    (v : NumberField.InfinitePlace ℚ) (f : I → ℚ) :
    -arch (Place.inf v) (log D)≤ log ((Place.inf v).abv x)-penalty (.inf v) f := by
  have t : (x:ℝ)≠0 := by intro s;rw [s,mul_zero] at g;norm_num at g
  have p : penalty (.inf v) f=0 := le_antisymm (penalty_le ..) (penalty_nonneg ..)
  rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),SigmaSum.real_log,p,sub_zero]
  have r := Real.log_nonneg g
  rw [Real.log_mul h.ne' t] at r
  linarith

theorem price (e : Step m q a r b) (s : Step m r b z c) (w : z%3=2)
    (cp : 0< C) (hq : q≤ C*m) (ha : a≤ C*m) :
    Pays (log (C^2:ℝ)) (chart (q:ℚ) a r b z c) (scale q a r b z c) := by
  intro v
  cases v with
  | fin v =>
    obtain ⟨j,hj⟩ := finite e s w v
    refine ⟨j,?_⟩
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h;cases h)),
      neg_zero,sub_nonneg]
    exact hj
  | inf v =>
    refine ⟨0,infinite (by positivity) ?_ v _⟩
    change 1≤(C:ℝ)^2*(↑(((r*z:ℕ):ℚ)/(↑(q*a):ℚ)):ℝ)
    rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,←mul_div_assoc]
    have d := Nat.mul_pos e.src.qp.pos e.src.ap.pos
    rw [le_div_iff₀ (by positivity),one_mul]
    have b : q*a≤ C^2*(r*z) := by
      rw [sq,mul_mul_mul_comm]
      exact Nat.mul_le_mul (hq.trans (Nat.mul_le_mul_left _ e.dst.lq.le))
        (ha.trans (Nat.mul_le_mul_left _ s.dst.lq.le))
    exact_mod_cast b

#print axioms infinite
#print axioms price
end
end SigmaTripleCharts

/-! Use the middle partial derivative to compute all three minors holding q and r fixed. -/

namespace SigmaTripleCharts
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open ArithmeticJacobian hiding logdet
open SigmaGenericPair (variableAt)
open SigmaThreeMin (phi Step disjoint)

variable {E : Type} [Field E] [CharZero E] {q a r b z c : E}
variable {d : Fin 3 → Derivation ℚ E E}

lemma vertical (h : Coordinates ![q,a,r] d) (t : E) :
    ordinary d ![q,t,r]=d 1 t := by
  have e (i) : d i q=if i=0 then 1 else 0 := by
    by_cases m : i=0 <;> simpa [m] using h.dual i 0
  have f (i) : d i r=if i=2 then 1 else 0 := by
    by_cases m : i=2 <;> simpa [m] using h.dual i 2
  have e' : ordinary d ![q,t,r]=(Matrix.of fun i j => d i (![q,t,r] j)).det := by
    unfold ordinary
    congr 1
  rw [e',Matrix.det_fin_three]
  norm_num [e,f]

def normalized (q a r b z c : E) : Fin 3 → E :=
  ![r*z/(q*a),z*(q^2+q+1)/(q*b*r),(q^2+q+1)*(r^2+r+1)/(q*r*c*z)]

theorem compute (h : Coordinates ![q,a,r] d)
    (e : b*r^2+1=(a+1)*(q^2+q+1)) (f : c*z^2+1=(b+1)*(r^2+r+1))
    (nb : b≠0) (nc : c≠0) (nz : z≠0) (i : Fin 3) :
    r^2*z*logdet d (chart q a r b z c i)=normalized q a r b z c i := by
  have nq : q≠0 := h.ai.ne_zero 0
  have na : a≠0 := h.ai.ne_zero 1
  have nr : r≠0 := h.ai.ne_zero 2
  have x : d 1 q=0 := by simpa using h.dual 1 0
  have y : d 1 a=1 := by simpa using h.dual 1 1
  have w : d 1 r=0 := by simpa using h.dual 1 2
  have u : d 1 b*r^2=q^2+q+1 := by
    have p := congrArg (d 1) e
    simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_one_eq_zero,
      smul_eq_mul,nsmul_eq_mul,x,y,w] at p
    linear_combination p
  have v : d 1 (c*z^2)=d 1 b*(r^2+r+1) := by
    rw [eq_sub_of_add_eq f]
    simp only [map_sub,map_add,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_one_eq_zero,
      smul_eq_mul,nsmul_eq_mul,w]
    ring
  fin_cases i
  · change r^2*z*logdet d ![q,a,r]=r*z/(q*a)
    rw [logdet,h.self,Fin.prod_univ_three]
    change r^2*z*(1/(q*a*r))=_
    field_simp
  · change r^2*z*logdet d ![q,b,r]=z*(q^2+q+1)/(q*b*r)
    rw [logdet,vertical h,Fin.prod_univ_three,←u]
    change r^2*z*(d 1 b/(q*b*r))=_
    field_simp
  change r^2*z*logdet d ![q,c*z^2,r]=(q^2+q+1)*(r^2+r+1)/(q*r*c*z)
  rw [logdet,vertical h,Fin.prod_univ_three,v,←u]
  change r^2*z*(d 1 b*(r^2+r+1)/(q*(c*z^2)*r))=_
  field_simp

#print axioms vertical
#print axioms compute
end
end SigmaTripleCharts

/-! Algebraicity of all chart entries follows from the two transition identities, without assuming that z belongs to the field. -/

namespace SigmaTripleCharts
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open ArithmeticJacobian hiding logdet
open SigmaGenericPair (variableAt)
open SigmaThreeMin (phi Step disjoint)

variable {E : Type} [Field E] [CharZero E] {q a r b z c : E}
variable {d : Fin 3 → Derivation ℚ E E}

lemma state {A : IntermediateField ℚ E} (hq : q∈A) (ha : a∈A)
    (e : b*r^2+1=(a+1)*(q^2+q+1)) : b*r^2∈A := by
  rw [eq_sub_of_add_eq e]
  exact sub_mem (mul_mem (add_mem ha (one_mem _))
    (add_mem (add_mem (pow_mem hq _) hq) (one_mem _))) (one_mem _)

lemma cofactor {A : IntermediateField ℚ E} (hq : q∈A) (ha : a∈A) (hr : r∈A) (n : r≠0)
    (e : b*r^2+1=(a+1)*(q^2+q+1)) : b∈A := by
  have v := div_mem (state hq ha e) (pow_mem hr 2)
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ n)] at v

lemma domain (e : b*r^2+1=(a+1)*(q^2+q+1)) (f : c*z^2+1=(b+1)*(r^2+r+1))
    (n : r≠0) : ∀ i j,chart q a r b z c i j∈Hull ![q,a,r] := by
  let X := ![q,a,r]
  have hq : q∈Hull X := axis X 0
  have ha : a∈Hull X := axis X 1
  have hr : r∈Hull X := axis X 2
  have hb := cofactor hq ha hr n e
  have ht := state hr hb f
  intro i j
  fin_cases j
  · exact hq
  · fin_cases i
    · exact ha
    · exact hb
    exact ht
  exact hr

lemma three (h : AlgebraicIndependent ℚ (SigmaJacobianClosure.triple q a r)) :
    AlgebraicIndependent ℚ ![q,a,r] := by
  let t : Fin 3 → Bool ⊕ Unit := ![.inl true,.inl false,.inr ()]
  have ht : Function.Injective t := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [t]
  rw [show ![q,a,r]=SigmaJacobianClosure.triple q a r ∘ t by
    funext i;fin_cases i <;> rfl]
  exact h.comp t ht

#print axioms state
#print axioms cofactor
#print axioms domain
#print axioms three
end
end SigmaTripleCharts

/-! Pass the three rational arrays and their normalized determinants to the ultraproduct. -/

namespace SigmaTripleCharts
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open ArithmeticJacobian hiding logdet
open SigmaGenericPair (variableAt)
open SigmaThreeMin (phi Step disjoint)

variable {u : Ultrafilter ℕ} {m q a r b z c : ℕ → ℕ} {C : ℕ}
variable {l : Tendsto m u atTop} {d : Fin 3 → Derivation ℚ (U u) (U u)}

abbrev castSeq (q : ℕ → ℕ) := fun i => (q i:ℚ)

lemma chart_lift (u : Ultrafilter ℕ) (q a r b z c : ℕ → ℕ) (j i : Fin 3) :
    liftQ u (fun n => chart (q n:ℚ) (a n) (r n) (b n) (z n) (c n) j i)=
      chart (variableAt u q) (variableAt u a) (variableAt u r) (variableAt u b)
        (variableAt u z) (variableAt u c) j i := by
  fin_cases i
  · rfl
  · fin_cases j
    · rfl
    · rfl
    change liftQ u (castSeq c*castSeq z^2)=variableAt u c*variableAt u z^2
    rw [map_mul,map_pow]
    rfl
  rfl

lemma normalize_lift (u : Ultrafilter ℕ) (q a r b z c : ℕ → ℕ) (j : Fin 3) :
    liftQ u (fun n => scale (q n) (a n) (r n) (b n) (z n) (c n) j)=
      normalized (variableAt u q) (variableAt u a) (variableAt u r) (variableAt u b)
        (variableAt u z) (variableAt u c) j := by
  have p (v) : variableAt u (phi ∘ v)=variableAt u v^2+variableAt u v+1 :=
    SigmaTwoPartials.phi_lift u v
  have t (v) : liftQ u (castSeq v)=variableAt u v := rfl
  have div (f g : ℕ → ℚ) : liftQ u (f/g)=liftQ u f/liftQ u g := mk_div f g
  have s : (fun n => scale (q n) (a n) (r n) (b n) (z n) (c n) j) =
      ![castSeq r*castSeq z/(castSeq q*castSeq a),
        castSeq z*castSeq (phi ∘ q)/(castSeq q*castSeq b*castSeq r),
        castSeq (phi ∘ q)*castSeq (phi ∘ r)/(castSeq q*castSeq r*castSeq c*castSeq z)] j := by
    funext n
    fin_cases j <;> simp [scale,castSeq]
  rw [s]
  fin_cases j <;> simp [normalized,div,t,p]

lemma positive {m q a r b z c : ℕ} (e : Step m q a r b) (s : Step m r b z c) (j : Fin 3) :
    scale q a r b z c j≠0 := by
  have q0 := e.src.qp.pos
  have a0 := e.src.ap.pos
  have r0 := e.dst.qp.pos
  have b0 := e.dst.ap.pos
  have z0 := s.dst.qp.pos
  have c0 := s.dst.ap.pos
  have p0 : 0< phi q := Nat.succ_pos _
  have t0 : 0< phi r := Nat.succ_pos _
  apply ne_of_gt
  fin_cases j <;> simp [scale] <;> positivity

#print axioms chart_lift
#print axioms normalize_lift
#print axioms positive
end
end SigmaTripleCharts

/-! Saturate the height and denominator bound at the three prime coordinates. -/

namespace SigmaTripleCharts
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open ArithmeticJacobian hiding logdet
open SigmaGenericPair (variableAt)
open SigmaThreeMin (phi Step disjoint)

variable {u : Ultrafilter ℕ} {m q a r b z c : ℕ → ℕ} {C : ℕ}
variable {l : Tendsto m u atTop} {d : Fin 3 → Derivation ℚ (U u) (U u)}

structure Two (C m q a r b z c : ℕ) : Prop where
  e : Step m q a r b
  s : Step m r b z c
  w : z%3=2
  hq : q≤ C*m
  ha : a≤ C*m
  hr : r≤ C*m

lemma grade_small {x : U u} (h : Grade l x 1) : x∈small (rate_top l) := by
  have e : liftQ u x.rep=x := mk_rep x
  rw [←e]
  apply mk_mem_bddHeight.mpr
  exact ⟨2,SigmaSaturation.twice (X:=x.rep) (e.symm ▸ (grade_one.mp h).2)⟩

lemma linear (l : Tendsto m u atTop) (cp : 0< C) (e : ∀ᶠ i in u,m i< q i ∧ q i≤ C*m i) :
    Grade l (variableAt u q) 1 := grade_one.mpr (SigmaBracketBound.light_bound l cp e)

abbrev axes (u : Ultrafilter ℕ) (q a r : ℕ → ℕ) := ![variableAt u q,variableAt u a,variableAt u r]

lemma mobile {B : ℕ → ℕ} (l : Tendsto m u atTop) (cp : SigmaEnvelope.Slow B)
    (e : ∀ᶠ i in u,m i< q i ∧ q i≤ B (m i)*m i) : Grade l (variableAt u q) 1 :=
  grade_one.mpr (SigmaEnvelope.Slow.light l cp e)

lemma fee {B : ℕ → ℕ} (l : Tendsto m u atTop) (cp : SigmaEnvelope.Slow B) :
    Loss u (rate m) (fun i => log ((B (m i):ℝ)^2)) := by
  refine ⟨fun i => Real.log_nonneg (one_le_pow₀ (cp.unit _)),?_⟩
  simp only [Real.log_pow]
  exact Tiny.mul (rate_top l) (cp.cheap l) (Nat.cast_nonneg 2)

theorem cover {B : ℕ → ℕ} (l : Tendsto m u atTop) (cp : SigmaEnvelope.Slow B)
    (s : ∀ᶠ i in u,Two (B (m i)) (m i) (q i) (a i) (r i) (b i) (z i) (c i))
    (k : Coordinates (axes u q a r) d) :
    Covered l (axes u q a r) d (variableAt u r^2*variableAt u z) := by
  have v : ∀ i,axes u q a r i∈small (rate_top l) := by
    intro i
    fin_cases i
    · exact grade_small (mobile l cp (q:=q) (s.mono fun _ h => ⟨h.e.src.lq,h.hq⟩))
    · exact grade_small (mobile l cp (q:=a) (s.mono fun _ h => ⟨h.e.src.la,h.ha⟩))
    exact grade_small (mobile l cp (q:=r) (s.mono fun _ h => ⟨h.e.dst.lq,h.hr⟩))
  have E := SigmaBracketBound.step (s.mono fun _ h => h.e)
  have S := SigmaBracketBound.step (s.mono fun _ h => h.s)
  have nb : variableAt u b≠0 := (large (x:=b) l (s.mono fun _ h => h.e.dst.la.le)).1
  have nc : variableAt u c≠0 := (large (x:=c) l (s.mono fun _ h => h.s.dst.la.le)).1
  have nz : variableAt u z≠0 := (large (x:=z) l (s.mono fun _ h => h.s.dst.lq.le)).1
  have nr : variableAt u r≠0 := k.ai.ne_zero 2
  let f := chart (variableAt u q) (variableAt u a) (variableAt u r)
    (variableAt u b) (variableAt u z) (variableAt u c)
  let y := fun i => scale (q i) (a i) (r i) (b i) (z i) (c i)
  have h (j) : liftQ u (fun i => y i j)=variableAt u r^2*variableAt u z*logdet d (f j) :=
    (normalize_lift u q a r b z c j).trans (compute k E S nb nc nz j).symm
  refine ⟨k,v,mul_ne_zero (pow_ne_zero _ nr) nz,Fin 3,inferInstance,f,_,fee l cp,domain E S nr,?_,?_⟩
  · intro j
    have n : liftQ u (fun i => y i j)≠0 :=
      mk_ne_zero.mpr (s.mono fun _ e => positive e.e e.s j)
    rw [h] at n
    exact logged.mp (right_ne_zero_of_mul n)
  apply paid (chart_lift u q a r b z c) h
  exact s.mono fun i e => price e.e e.s e.w (cp.pos (m i)) e.hq e.ha

#print axioms grade_small
#print axioms linear
#print axioms mobile
#print axioms fee
#print axioms cover
end
end SigmaTripleCharts
