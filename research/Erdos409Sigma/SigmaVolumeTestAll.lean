import SigmaSaturationAll

/-! A local test for the finite and real parts of the determinant of ordinary differentials. -/

namespace SigmaVolumeTest
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaExcess (den_eq split_height)

variable {I J : Type} [Fintype I] {a : I → ℚ} {x y : ℚ} {C L : ℝ}

def gain (a : I → ℚ) (y : ℚ) :=
  den y-2*(∑ i,den (a i))+max 0 (size y-∑ i,size (a i))

def earn (a : I → ℚ) (y : ℚ) (v : Place ℚ) :=
  localDen y v-2*(∑ i,localDen (a i) v)+arch v (max 0 (size y-∑ i,size (a i)))

lemma earn_mean (a : I → ℚ) (y : ℚ) : HasMean (earn a y) (gain a y) := by
  have g := hasMean_sum (s:=Finset.univ) (f:=fun i => localDen (a i))
    (m:=fun i => den (a i)) (fun _ _ => den_mean _)
  exact ((den_mean y).sub (g.const_mul _)).add (hasMean_arch _)

theorem control (a : I → ℚ) (y : ℚ) :
    den y≤ gain a y+2*(∑ i,den (a i)) ∧
    height y≤(∑ i,height (a i))+gain a y+∑ i,den (a i) := by
  simp only [split_height,Finset.sum_add_distrib,gain]
  constructor
  · linarith only [le_max_left (0:ℝ) (size y-∑ i,size (a i))]
  linarith only [le_max_right (0:ℝ) (size y-∑ i,size (a i))]

lemma price (h : ∀ j,a j≠0) (v : Place ℚ) :
    penalty v a≤ ∑ j,|log (v.abv (a j))| := by
  by_cases d : ∀ j,v.abv (a j)=1
  · rw [penalty_of_unit d]
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  obtain ⟨i,l⟩ := not_forall.mp d
  exact ((penalty_le ..).trans ((Transfer.step_ticks v (a i)).le_abs_log
    (v.abv.pos (h i)) l)).trans
    (Finset.single_le_sum (f:=fun j => |log (v.abv (a j))|)
      (fun _ _ => abs_nonneg _) (mem_univ i))

#print axioms earn_mean
#print axioms control
#print axioms price
end
end SigmaVolumeTest

/-! The logarithmic chart detects any positive excess of the ordinary determinant. -/

namespace SigmaVolumeTest
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaExcess (den_eq split_height)

variable {I J : Type} [Fintype I] {a : I → ℚ} {x y : ℚ} {C L : ℝ}

lemma det_log (n : ∀ i,a i≠0) (hx : x≠0) (e : y=x*∏ i,a i) (v : Place ℚ) :
    log (v.abv y) = log (v.abv x)+∑ i,log (v.abv (a i)) := by
  have u (i) (_ : i∈Finset.univ) := (v.abv.pos (n i)).ne'
  rw [e,map_mul,map_prod,Real.log_mul (v.abv.pos hx).ne'
    (Finset.prod_ne_zero_iff.mpr u),Real.log_prod u]

lemma local_price (n : ∀ i,a i≠0) (v : FinPlace ℚ) :
    penalty v.place a+(∑ i,log (v.abv (a i)))≤2*∑ i,localDen (a i) v.place := by
  apply (add_le_add_left (price n v.place) _).trans
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have w := (SigmaExcess.parts (a i) (.fin v)).le
  rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h)),add_zero] at w
  exact w

lemma test (n : ∀ i,a i≠0) (hx : x≠0) (e : y=x*∏ i,a i) (v : Place ℚ)
    (h : 0< earn a y v) : earn a y v≤ log (v.abv x)-penalty v a := by
  have w := det_log n hx e v
  cases v with
  | fin v =>
    have d : 0≤∑ i,localDen (a i) (.fin v) := sum_nonneg fun _ _ => ld_nn ..
    have t := local_price n v
    rw [earn,arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h)),
      add_zero] at h ⊢
    have p : 0< localDen y (.fin v) := by linarith only [h,d]
    rw [localDen,max_eq_right ((lt_max_iff.mp p).resolve_left (lt_irrefl _)).le]
    change penalty (.fin v) a+(∑ i,log (v.abv (a i)))≤2*∑ i,localDen (a i) (.fin v) at t
    simp only [Place.abv_fin] at w ⊢
    linarith only [w,t]
  | inf v =>
    have p : penalty (.inf v) a=0 := le_antisymm (penalty_le ..) (penalty_nonneg ..)
    simp only [earn,localDen,sum_const_zero,mul_zero,sub_zero,zero_add] at h ⊢
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl))] at h ⊢
    have t := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
    have d := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => size_nn (a i))
    have k : 0< size y := by linarith only [d,t]
    rw [p,sub_zero,max_eq_right t.le,size,
      max_eq_right ((lt_max_iff.mp k).resolve_left (lt_irrefl _)).le]
    simp only [real_log] at w ⊢
    have le := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      show log (a i:ℝ)≤ size (a i) from le_max_right ..)
    linarith only [w,le]

#print axioms det_log
#print axioms local_price
#print axioms test
end
end SigmaVolumeTest

/-! Any available chart may be added to a family that meets the baseline at every place. -/

namespace SigmaVolumeTest
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaExcess (den_eq split_height)

variable {I J : Type} [Fintype I] {a : I → ℚ} {x y : ℚ} {C L : ℝ}

def Covers (C : ℝ) (g : ℚ) (F : J → I → ℚ) (D : J → ℚ) :=
  ∀ v : Place ℚ,∃ t,-arch v C≤ log (v.abv (g*D t))-penalty v (F t)

variable {g : ℚ} {F : J → I → ℚ} {D : J → ℚ}

lemma Covers.use (c : Covers C g F D) (cp : 0≤ C) (ng : g≠0)
    (t : J) (n : ∀ i,F t i≠0) (nd : ∀ j,D j≠0) (v : Place ℚ) :
    ∃ j,earn (F t) (g*D t*∏ i,F t i) v-arch v C-log (v.abv g)≤
      log (v.abv (D j))-penalty v (F j) := by
  have l : 0≤ arch v C := by
    cases v with
    | inf w =>
      rw [arch_eq (by exact (show (Place.inf w).IsInf from rfl))]
      exact cp
    | fin w =>
      rw [arch_eq_zero (by exact (show ¬(Place.fin w).IsInf from by intro h; cases h))]
  rcases lt_or_ge 0 (earn (F t) (g*D t*∏ i,F t i) v) with h|h
  · have m := test n (mul_ne_zero ng (nd t)) rfl v h
    rw [map_mul,Real.log_mul (v.abv.pos ng).ne' (v.abv.pos (nd t)).ne'] at m
    exact ⟨t,by linarith only [m,l]⟩
  obtain ⟨j,m⟩ := c v
  rw [map_mul,Real.log_mul (v.abv.pos ng).ne' (v.abv.pos (nd j)).ne'] at m
  exact ⟨j,by linarith only [h,m]⟩

theorem Covers.bound [Finite J] (c : Covers C g F D) (cp : 0≤ C) (ng : g≠0)
    (n : ∀ j i,F j i≠0) (nd : ∀ j,D j≠0) (t : J)
    (bound : ∀ sel : Place ℚ → J, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (D (sel v))) - penalty v (F (sel v))) ≤ L) :
    gain (F t) (g*D t*∏ i,F t i)-C≤ L := by
  choose sel hs using c.use cp ng t (n t) nd
  have hm : HasMean (fun v : Place ℚ => log (v.abv (D (sel v))) - penalty v (F (sel v)))
      (∑ᶠ v : Place ℚ, v.weight * (log (v.abv (D (sel v))) - penalty v (F (sel v)))) :=
    ⟨(finiteSupport_log D sel).sub (finiteSupport_penalty n sel),rfl⟩
  have l := ((earn_mean (F t) (g*D t*∏ i,F t i)).sub (hasMean_arch C)).sub (hasMean_log g)
  rw [sub_zero] at l
  exact (l.le hm hs).trans (bound sel)

#print axioms Covers.use
#print axioms Covers.bound
end
end SigmaVolumeTest

/-! A rational ultraproduct formulation of the relative Jacobian bound, separated from the choice of charts. -/

namespace SigmaVolumeTest
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaExcess (den_eq split_height)

variable {I J : Type} [Fintype I] {C : ℝ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {F : J → I → U u} {D : J → U u}
variable {g y : U u} {a : I → U u}

def Budget (u : Ultrafilter ℕ) (H : ℕ → ℝ) (F : J → I → U u) (D : J → U u) :=
  ∀ ε : ℝ,0< ε → ∀ᶠ n in u,∀ sel : Place ℚ → J, ∑ᶠ v : Place ℚ, v.weight *
    (log (v.abv ((D (sel v)).rep n)) - penalty v (fun i => (F (sel v) i).rep n))
      ≤ charge ℚ ℚ + ε*H n

/-- An archimedean loss of negligible size on the logarithmic scale. -/
def Loss (u : Ultrafilter ℕ) (H C : ℕ → ℝ) :=
  (∀ i,0 ≤ C i) ∧ Tiny u H C

lemma Loss.zero (l : Tendsto H u atTop) : Loss u H 0 :=
  ⟨fun _ => le_rfl,Tiny.const l 0⟩

lemma Loss.add {C B : ℕ → ℝ} (h : Loss u H C) (g : Loss u H B) : Loss u H (C+B) :=
  ⟨fun i => add_nonneg (h.1 i) (g.1 i),h.2.add g.2⟩

def Paid (C : ℕ → ℝ) (g : U u) (F : J → I → U u) (D : J → U u) :=
  ∀ᶠ n in u,Covers (C n) (g.rep n) (fun j i => (F j i).rep n) (fun j => (D j).rep n)

variable {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
variable {φ : K →+* U u}

theorem budget [DecidableEq I] [Fintype J] [Nonempty J]
    (m : Model H φ) (b : Basis I K Ω[K⁄ℚ]) (w : J → I → K)
    (a : ∀ j i,φ (w j i)=F j i)
    (z : ∀ j,φ (b.det (fun i => dlog ℚ (w j i)))=D j)
    (nf : ∀ j i,F j i≠0) (nd : ∀ j,D j≠0) : Budget u H F D := by
  let d := fun j => b.det (fun i => dlog ℚ (w j i))
  have hf (j i) : w j i≠0 := (map_ne_zero φ).mp (ne_of_eq_of_ne (a j i) (nf j i))
  have hd (j) : d j≠0 := (map_ne_zero φ).mp (ne_of_eq_of_ne (z j) (nd j))
  have ht := fun w => mem_bddHeight.mp (m.ht w)
  have hl : ∃ l : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ l := ⟨_,fun _ => le_rfl⟩
  intro ε e
  have h := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hl m.lim (cheap_Q m.lim) ht b w hf d (fun _ => rfl) hd e
  filter_upwards [h] with i hi
  intro sel
  simpa only [d,z,a] using hi sel

#print axioms budget
end
end SigmaVolumeTest

/-! The normalized ordinary determinant has negligible positive excess under a covered budget. -/

namespace SigmaVolumeTest
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaExcess (den_eq split_height)

variable {I J : Type} [Fintype I] {C : ℝ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {F : J → I → U u} {D : J → U u}
variable {g y : U u} {a : I → U u}

omit [Fintype I] in
lemma away (n : y≠0) : ∀ᶠ i in u,y.rep i≠0 := mk_ne_zero.mp (by rwa [mk_rep])

lemma represent {w : U u} (e : y=g*w*∏ i,a i) :
    ∀ᶠ n in u,g.rep n*w.rep n*(∏ i,(a i).rep n)=y.rep n := by
  have z : liftQ u (g.rep*w.rep*(∏ i,(a i).rep))=y := by
    rw [map_mul,map_mul,map_prod,liftQ,mk_rep,mk_rep]
    simp only [mk_rep,e]
  filter_upwards [mk_eq_iff.mp z] with i hi
  simpa only [Pi.mul_apply,Finset.prod_apply] using hi

def Fine (u : Ultrafilter ℕ) (H : ℕ → ℝ) (a : I → U u) (y : U u) :=
  Tiny u H (fun n => gain (fun i => (a i).rep n) (y.rep n))

theorem Budget.fine {C : ℕ → ℝ} [Finite J] (l : Tendsto H u atTop) (b : Budget u H F D)
    (c : Paid C g F D) (cp : Loss u H C) (ng : g≠0)
    (nf : ∀ j i,F j i≠0) (nd : ∀ j,D j≠0) (t : J)
    (e : y=g*D t*∏ i,F t i) : Fine u H (F t) y := by
  have h := eventually_all.mpr fun j => eventually_all.mpr fun i => away (nf j i)
  have w := eventually_all.mpr fun j => away (nd j)
  intro ε ep
  have q : 0< ε/2 := by positivity
  filter_upwards [c,h,w,away ng,represent e,b _ q,cp.2.add (Tiny.const l (charge ℚ ℚ)) _ q]
    with i hi m n p z r d
  have v := Covers.bound hi (cp.1 i) p m n t r
  rw [z] at v
  linarith only [v,d]

#print axioms away
#print axioms represent
#print axioms Loss.zero
#print axioms Loss.add
#print axioms Budget.fine
end
end SigmaVolumeTest

/-! Transfer the denominator and additive height estimates to polynomial scales. -/

namespace SigmaVolumeTest
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta ArithmeticJacobian SigmaSum
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaExcess (den_eq split_height)

variable {I J : Type} [Fintype I] {C : ℝ}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {F : J → I → U u} {D : J → U u}
variable {g y : U u} {a : I → U u}
open SigmaLookup SigmaDenominators SigmaBracketBound
variable {N : ℕ → ℕ} {l : Tendsto N u atTop} {m : ℕ}

def Grade (l : Tendsto N u atTop) (y : U u) (m : ℕ) :=
  y∈regular l ∧ Tiny u (rate N) (fun n => height (y.rep n)-m*rate N n)

lemma grade_one : Grade l y 1 ↔ Light l y := by
  simp only [Grade,Nat.cast_one,one_mul,SigmaBracketBound.Light,fits]

lemma grade_zero : Grade l y 0 ↔ y∈Base l := by
  simp only [Grade,Nat.cast_zero,zero_mul,sub_zero]
  rw [←mem_little (hh:=rate_top l)]
  exact ⟨And.right,fun h => ⟨(regular l).algebraMap_mem ⟨_,h⟩,h⟩⟩

lemma all_den (s : ∀ i,a i∈regular l) :
    Tiny u (rate N) (fun n => ∑ i,den ((a i).rep n)) := by
  apply Tiny.sum (rate_top l) Finset.univ (fun i n => den ((a i).rep n))
  intro i _
  simp only [den_eq]
  exact mem_regular.mp (s i)

lemma Fine.whole (h : Fine u (rate N) a y) (s : ∀ i,a i∈regular l) :
    y∈regular l := by
  apply mem_regular.mpr
  apply (Tiny.add h (Tiny.mul (rate_top l) (all_den s) (by norm_num : (0:ℝ)≤2))).mono
  refine .of_forall fun n => ?_
  rw [←den_eq]
  exact (control _ _).1

theorem Fine.grade {w : I → ℕ} (h : Fine u (rate N) a y) (s : ∀ i,Grade l (a i) (w i)) :
    Grade l y (∑ i,w i) := by
  have g := fun i => (s i).1
  refine ⟨h.whole g,?_⟩
  have k := Tiny.sum (rate_top l) Finset.univ
    (fun i n => height ((a i).rep n)-(w i:ℝ)*rate N n) (fun i _ => (s i).2)
  apply ((k.add h).add (all_den g)).mono
  refine .of_forall fun n => ?_
  rw [sum_sub_distrib,←sum_mul,Nat.cast_sum]
  linarith only [(control (fun i => (a i).rep n) (y.rep n)).2]

#print axioms grade_one
#print axioms grade_zero
#print axioms all_den
#print axioms Fine.whole
#print axioms Fine.grade
end
end SigmaVolumeTest
