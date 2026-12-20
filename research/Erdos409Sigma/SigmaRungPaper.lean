import SigmaPinnedPacket

/-! Small hitting sets for chains with bounded-degree predictions of three successive bases. -/

/-! A finite family of bivariate equations can be replaced by one equation. -/

namespace SigmaRung
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaSieve (Chain later definite)
open SigmaAtlas (ZeroAt Bidegree)
open SigmaPivots (Pins Short Marks)
open SigmaPinned (part short marks)
variable {N L i j n m : ℕ} {a q b r : ℕ → ℕ}
variable {Y Z : Polynomial (ℤ[X])} {I : Type}

lemma multiply (h : Bidegree n Y) (g : Bidegree m Z) :
    Bidegree (n+m) (Y*Z) := by
  refine ⟨mul_ne_zero h.1 g.1,lt_of_le_of_lt natDegree_mul_le (Nat.add_lt_add h.2.1 g.2.1),?_⟩
  intro t
  rw [coeff_mul]
  have p : 0 < n+m := by have := h.2.1; omega
  apply (Nat.le_sub_one_iff_lt p).mp
  apply natDegree_sum_le_of_forall_le
  intro f _
  apply natDegree_mul_le.trans
  exact (Nat.le_sub_one_iff_lt p).mpr (Nat.add_lt_add (h.2.2 _) (g.2.2 _))

lemma combine (f : I → Polynomial (ℤ[X])) (s : Finset I) (h : ∀ t,Bidegree n (f t)) :
    Bidegree (s.card*n+1) (∏ t∈s,f t) ∧
    ∀ u v, (∃ t∈s,ZeroAt (f t) u v) → ZeroAt (∏ t∈s,f t) u v := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty,zero_mul,zero_add,prod_empty]
    refine ⟨⟨one_ne_zero,by simp,?_⟩,by simp⟩
    intro l
    by_cases e : l=0 <;> simp [coeff_one,e]
  | @insert i s e ih =>
    rw [card_insert_of_notMem e,prod_insert e,add_mul,one_mul,add_comm (s.card*n),add_assoc]
    refine ⟨multiply (h _) ih.1,?_⟩
    rintro u v ⟨t,w,k⟩
    unfold ZeroAt
    rw [evalEval_mul]
    rcases mem_insert.mp w with rfl|r
    · exact mul_eq_zero_of_left k _
    exact mul_eq_zero_of_right _ (ih.2 _ _ ⟨t,r,k⟩)

#print axioms multiply
#print axioms combine
end
end SigmaRung

/-! Linear functionals can retain any one nonzero coefficient while lowering the field. -/

namespace SigmaRung
noncomputable section
open Filter Finset
open scoped Classical
open IntermediateField
variable {E I J : Type} [Field E] [CharZero E] {H : IntermediateField ℚ E}
variable {d : ℕ} {x : I → E} {y : E} {c w : I × Fin d → E}

lemma detect (H : IntermediateField ℚ E) (z : E) (e : z≠0) :
    ∃ f : E →ₗ[H] H,f z=1 := by
  obtain ⟨p,t⟩ := (Algebra.linearMap H E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective H E))
  refine ⟨p.comp (LinearMap.mulRight H z⁻¹),?_⟩
  change p (z*z⁻¹)=1
  rw [mul_inv_cancel₀ e]
  have h : p (algebraMap H E 1)=1 := LinearMap.congr_fun t 1
  rwa [map_one] at h

def down (f : E →ₗ[H] H) (c : I × Fin d → E) (i : I × Fin d) : E :=
  f (c i)

lemma reduce (f : E →ₗ[H] H) {a : E} (h : a∈H) (z : E) :
    (f (a*z) : E) = a*(f z : E) := by
  let b : H := ⟨a,h⟩
  change (f (b • z) : E) = _
  rw [map_smul]
  rfl

variable [Fintype I]

def zero (c w : I × Fin d → E) := ∑ j,∑ i,w (i,j)*c (i,j)=0

lemma push (f : E →ₗ[H] H) (h : ∀ i,w i∈H) (v : zero c w) :
    zero (down f c) w := by
  have e := congrArg (fun z => (f z : E)) (show ∑ j,∑ i,w (i,j)*c (i,j)=0 from v)
  simp only [map_sum,map_zero,IntermediateField.coe_sum,IntermediateField.coe_zero,reduce f (h _)] at e
  exact e

omit [CharZero E] in
lemma zero_span {S : Set (I × Fin d → E)} (h : ∀ v∈S,zero c v)
    (g : w ∈ Submodule.span E S) : zero c w := by
  induction g using Submodule.span_induction with
  | mem v e => exact h _ e
  | zero => simp [zero]
  | add a b _ _ ha hb =>
    simp only [zero,Pi.add_apply,add_mul,sum_add_distrib] at *
    rw [ha,hb,add_zero]
  | smul t a _ ha =>
    simp only [zero,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum] at *
    rw [ha,mul_zero]

#print axioms detect
#print axioms reduce
#print axioms push
#print axioms zero_span
end
end SigmaRung

/-! A spanning set of rows over a small field preserves nonzero specializations. -/

namespace SigmaRung
noncomputable section
open Filter Finset
open scoped Classical
open IntermediateField
variable {E I J : Type} [Field E] [CharZero E] {H : IntermediateField ℚ E}
variable {d : ℕ} {x : I → E} {y : E} {c w : I × Fin d → E}
open SigmaMoving (series series_coeff series_map series_at)
variable [Fintype I] {S : Set (I × Fin d → E)}

def frame (x : I → E) (y : E) (k : I × Fin d) := x k.1*y^k.2.val

def slot (c : I × Fin d → E) (x : I → E) (j : Fin d) := ∑ i,x i*c (i,j)

def valid (c : I × Fin d → E) (x : I → E) (y : E) :=
  zero c (frame x y) ∧ ∃ j,slot c x j≠0

open Polynomial in
lemma algebraic (h : ∀ i,x i∈H) (g : frame (d:=d) x y ∈ Submodule.span E S)
    (m : ∀ w∈S,∀ i,w i∈H) (v : ∀ w∈S,zero c w) (p : ∃ j,slot c x j≠0) :
    y ∈ H.acl := by
  obtain ⟨t,k⟩ := p
  obtain ⟨f,e⟩ := detect H _ k
  have z := zero_span (fun w h => push f (m w h) (v w h)) g
  let b := fun j => f (slot c x j)
  apply mem_acl.mpr
  refine ⟨series b,fun r => ?_,?_⟩
  · have u := series_coeff b t
    rw [r,coeff_zero] at u
    exact zero_ne_one (u.trans e)
  rw [aeval_def,← eval_map,series_map,series_at]
  refine Eq.trans ?_ z
  apply sum_congr rfl
  intro j _
  have u : algebraMap H E (b j)=∑ i,x i*down f c (i,j) := by
    change (f (∑ i,x i*c (i,j)) : E)=_
    simp only [map_sum,IntermediateField.coe_sum,reduce f (h _),down]
  rw [u,sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [frame]
  ring

#print axioms algebraic
end
end SigmaRung

/-! A finite sample suffices to certify every algebraic output. -/

namespace SigmaRung
noncomputable section
open Filter Finset
open scoped Classical
open IntermediateField
variable {E I J : Type} [Field E] [CharZero E] {H : IntermediateField ℚ E}
variable {d : ℕ} {x : I → E} {y : E} {c w : I × Fin d → E}
open SigmaMoving (series series_coeff series_map series_at)
variable [Fintype I] {S : Set (I × Fin d → E)}

lemma stage (X : J → I → E) (Y : J → E)
    (p : ∀ t,valid c (X t) (Y t)) :
    ∃ R : Set J,R.Finite ∧ ∀ H : IntermediateField ℚ E,
      (∀ t∈R,(∀ i,X t i∈H) ∧ Y t∈H) →
      ∀ t,(∀ i,X t i∈H) → Y t∈H.acl := by
  let W := fun t => frame (d:=d) (X t) (Y t)
  obtain ⟨S,h,g,l⟩ := exists_linearIndependent E (Set.range W)
  have : Finite S := l.finite
  choose f e using fun i : S => h i.property
  refine ⟨Set.range f,Set.finite_range _,fun H b t y => ?_⟩
  refine algebraic (S:=S) (c:=c) y ?_ ?_ ?_ (p t).2
  · rw [g]
    exact Submodule.subset_span (Set.mem_range_self t)
  · intro w u i
    let a : S := ⟨w,u⟩
    have z : W (f a)=w := e a
    rw [← z]
    obtain ⟨r,k⟩ := b _ (Set.mem_range_self a)
    exact mul_mem (r _) (pow_mem k _)
  intro w u
  obtain ⟨i,rfl⟩ := h u
  exact (p i).1

#print axioms stage
end
end SigmaRung

/-! Three polynomial predictions can successively use every earlier base. -/

namespace SigmaRung
noncomputable section
open Filter Finset
open scoped Classical
open IntermediateField
variable {E I J : Type} [Field E] [CharZero E] {H : IntermediateField ℚ E}
variable {d : ℕ} {x : I → E} {y : E} {c w : I × Fin d → E}
variable {q : ℕ → E} {k : Fin 3}

abbrev Powers (d : ℕ) := Fin 3 → Fin d
abbrev Book (d : ℕ) (E : Type) := Fin 3 → Powers d × Fin d → E

def features (d : ℕ) (q : ℕ → E) (k : Fin 3) (p : Powers d) :=
  ∏ i : Fin 3, if i≤ k then q i.val^(p i).val else 1

def accepts (b : Book d E) (q : ℕ → E) :=
  ∀ k : Fin 3,valid (b k) (features d q k) (q (k.val+1))

lemma built (h : ∀ i≤ k.val,q i∈H) (p : Powers d) : features d q k p∈H := by
  apply prod_mem
  intro i _
  split
  · exact pow_mem (h _ (by omega)) _
  exact one_mem H

lemma sample {b : Book d E} (Q : J → ℕ → E) (p : ∀ t,accepts b (Q t)) :
    ∃ R : Set J,R.Finite ∧ ∀ H : IntermediateField ℚ E,H.acl=H →
      (∀ t∈R,∀ i≤3,Q t i∈H) →
      ∀ t,Q t 0∈H → ∀ i≤3,Q t i∈H := by
  choose R m h using fun k : Fin 3 =>
    stage (fun t => features d (Q t) k) (fun t => Q t (k.val+1)) (fun t => p t k)
  refine ⟨⋃ k,R k,Set.finite_iUnion m,?_⟩
  intro H e u t y i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro a
    rcases i with _|i
    · exact y
    let k : Fin 3 := ⟨i,by omega⟩
    have z (s) (f : s∈R k) := u s (Set.mem_iUnion.mpr ⟨k,f⟩)
    have r := h k H (fun s f => ⟨built (fun j l => z s f j (by omega)),z s f _ a⟩)
      t (built (fun j l => ih j (by change j≤ i at l; omega) (by change j≤ i at l; omega)))
    rwa [e] at r

#print axioms built
#print axioms sample
end
end SigmaRung

/-! The nonzero coefficient at each input survives in the rational ultrapower. -/

namespace SigmaRung
noncomputable section
open Filter Finset
open scoped Classical
open IntermediateField
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog SigmaVojta
open SigmaPivots (col point shared)
open SigmaSieve (Chain)
open SigmaVolumeModel (Hull)
variable {u : Ultrafilter ℕ} {d : ℕ} {k : Fin 3} {b : ℕ → Book d ℚ}
variable {T : ℕ → Type} {lvl : ℕ → ℕ} {q a : ∀ n,T n → ℕ → ℕ}

def bound (u : Ultrafilter ℕ) (b : ℕ → Book d ℚ) : Book d (U u) :=
  fun k i => liftQ u (fun n => b n k i)

def base (u : Ultrafilter ℕ) (r : ℕ → ℕ → ℚ) :=
  fun i => liftQ u (fun n => r n i)

variable {r : ℕ → ℕ → ℚ}

lemma feature_lift (p : Powers d) :
    features d (base u r) k p=liftQ u (fun n => features d (r n) k p) := by
  have v (i : Fin 3) : (if i≤ k then base u r i.val^(p i).val else 1) =
      liftQ u (fun n => if i≤ k then r n i.val^(p i).val else 1) := by
    by_cases h : i≤ k
    · simp only [h,ite_true,base,← map_pow]
      rfl
    simp only [h,ite_false]
    exact (map_one (liftQ u)).symm
  unfold features
  simp_rw [v]
  rw [← map_prod]
  apply congrArg
  funext n
  rw [Finset.prod_apply]

lemma slot_lift (j : Fin d) :
    slot (bound u b k) (features d (base u r) k) j =
      liftQ u (fun n => slot (b n k) (features d (r n) k) j) := by
  simp only [slot,feature_lift,bound,←map_mul,←map_sum]
  apply congrArg
  funext n
  rw [Finset.sum_apply]
  rfl

lemma lift (u : Ultrafilter ℕ) (p : ∀ n,accepts (b n) (r n)) :
    accepts (bound u b) (base u r) := by
  intro k
  constructor
  · unfold zero frame
    simp only [feature_lift,bound,base,←map_pow,←map_mul,←map_sum]
    have g (n) := (p n k).1
    rw [← map_zero (liftQ u)]
    apply congrArg
    funext n
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
    exact g n
  by_contra! h
  have z : ∀ᶠ n in u,∀ j,slot (b n k) (features d (r n) k) j=0 := by
    apply (eventually_all).mpr
    intro j
    have t := h j
    rw [slot_lift,← map_zero (liftQ u)] at t
    exact mk_eq_mk.mp t
  obtain ⟨n,w⟩ := z.exists
  obtain ⟨j,v⟩ := (p n k).2
  exact v (w j)

#print axioms feature_lift
#print axioms slot_lift
#print axioms lift
end
end SigmaRung

/-! The finite anchors feed the arithmetic derivative estimate for three successive transitions. -/

namespace SigmaRung
noncomputable section
open Filter Finset
open scoped Classical
open IntermediateField
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog SigmaVojta
open SigmaPivots (col point shared)
open SigmaSieve (Chain)
open SigmaVolumeModel (Hull)
variable {u : Ultrafilter ℕ} {d : ℕ} {k : Fin 3} {b : ℕ → Book d ℚ}
variable {T : ℕ → Type} {lvl : ℕ → ℕ} {q a : ∀ n,T n → ℕ → ℕ}
open SigmaPivots (independent initial_in shared_sub dependent)
open SigmaUltralog (Z)

def read (b : Book d ℚ) (q : ℕ → ℕ) := accepts b (fun i => (q i : ℚ))

lemma small {M : ℕ} {z w : ℕ → ℕ} (r : Chain M 3 w z) (i : Fin 4) :
    0 < z i.val ∧ z i.val ≤ M^5 := by
  obtain ⟨h,p,_,_,_,_,_,g⟩ := r.1 i.val (by omega)
  exact ⟨p.pos,(Nat.le_self_pow (by decide : (2:ℕ)≠0) _).trans
    ((Nat.le_mul_of_pos_left _ h.pos).trans g)⟩

theorem avoid [∀ n,Nonempty (T n)] (l : ∀ n,n≤ lvl n)
    (w : ∀ n i,Chain (lvl n) 3 (a n i) (q n i)) (e : ∀ n i,read (b n) (q n i))
    (sp : ∀ n,SigmaWide.Wide (fun i => point (q n i) (a n i)) n) : False := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have t : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have lm : Tendsto lvl u atTop := tendsto_atTop_mono l t
  let Q := fun f : ∀ n,T n => base u (fun n i => (q n (f n) i : ℚ))
  have r (f : ∀ n,T n) : accepts (bound u b) (Q f) :=
    lift (r:=fun n i => (q n (f n) i : ℚ)) u (fun n => e n (f n))
  obtain ⟨R,o,z⟩ := sample Q r
  let := o.fintype
  let p : ℕ → R × Fin 4 → ℕ := fun n j => q n (j.1.val n) j.2.val
  obtain ⟨S,v,h⟩ := SigmaPick.subset (Z u p)
  let s : ℕ → S → ℕ := fun n i => p n i
  let k := 5*Fintype.card S+1
  obtain ⟨f,g⟩ := SigmaWide.copies t s (fun n i => point (q n i) (a n i)) v sp k
  have pos (n) : 0 < lvl n := by
    let i : T n := Classical.arbitrary _
    have x := small (w n i) 0
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0,zero_pow (by decide)] at x;omega
  let U₀ := fun n i => q n (f i n)
  apply dependent (D:=5) (s:=s) (q:=U₀) (a:=fun n i => a n (f i n))
    lm pos (fun n i => w n (f i n)) (fun n i => small (w n (i.val.1.val n)) i.val.2) _
    (by rw [Fintype.card_fin]) (independent g)
  have b₀ (a) (m : a∈R) (i) (j : i≤3) : Q a i∈shared u s U₀ :=
    shared_sub u s U₀ (h (⟨a,m⟩,⟨i,by omega⟩))
  exact fun i => z _ (acl_acl _) b₀ (f i) (initial_in u s U₀ i)

#print axioms small
#print axioms avoid
end
end SigmaRung

/-! All initial pairs satisfying a fixed book lie on one plane curve of uniformly bounded degree. -/

namespace SigmaRung
noncomputable section
open Filter Finset
open scoped Classical
open SigmaPivots (point matrix matrix_ne evaluate)
open SigmaLong (eqn eqn_bi)
open SigmaAtlas (Bidegree ZeroAt)
open SigmaSieve (Chain)
open MvPolynomial

abbrev Packet (N : ℕ) {d : ℕ} (p : Book d ℚ) :=
  {z : (ℕ → ℕ) × (ℕ → ℕ) // Chain N 3 z.2 z.1 ∧ read p z.1}

def Law (D N : ℕ) {d : ℕ} (p : Book d ℚ) :=
  ∃ P : MvPolynomial Bool ℚ, P ∈ restrictDegree Bool ℚ D ∧ P≠0 ∧
    ∀ q a,Chain N 3 a q → read p q → aeval (SigmaPaint.point (point q a)) P=0

lemma wide {D N d : ℕ} {p : Book d ℚ} (h : ¬ Law D N p) :
    SigmaWide.Wide (fun z : Packet N p => point z.1.1 z.1.2) D := by
  intro P b c
  by_contra! a
  exact h ⟨P,b,c,fun q r e f => a ⟨(q,r),e,f⟩⟩

theorem relation (d : ℕ) : ∃ D : ℕ,∀ N≥ D,∀ p : Book d ℚ,Law D N p := by
  by_contra! h
  choose lvl v p g using h
  let T n := Packet (lvl n) (p n)
  have : ∀ n,Nonempty (T n) := by
    intro n
    have w : (1 : MvPolynomial Bool ℚ) ∈ restrictDegree Bool ℚ n := by
      rw [mem_restrictDegree]
      simp
    obtain ⟨z,_⟩ := wide (g n) 1 w one_ne_zero
    exact ⟨z⟩
  exact avoid (T:=T) (b:=p) (q:=fun _ z => z.1.1) (a:=fun _ z => z.1.2)
    v (fun _ z => z.2.1) (fun _ z => z.2.2) (fun n => wide (g n))

open Polynomial in
theorem curve (d : ℕ) : ∃ n : ℕ,∀ᶠ N : ℕ in atTop,∀ p : Book d ℚ,
    ∃ Y : Polynomial (ℤ[X]), Bidegree n Y ∧
      ∀ a q,Chain N 3 a q → read p q → ZeroAt Y (q 0) (a 0) := by
  obtain ⟨D,k⟩ := relation d
  refine ⟨D+1+1,?_⟩
  filter_upwards [eventually_ge_atTop D] with N l
  intro p
  obtain ⟨P,h,i,t⟩ := k N l p
  refine ⟨eqn (matrix D P),eqn_bi (matrix_ne h i),?_⟩
  intro a q g w
  exact SigmaLong.zero ((evaluate h q a).symm.trans (t _ _ g w))

#print axioms wide
#print axioms relation
#print axioms curve
end
end SigmaRung

/-! A common list of actual pairs hits every window of successive three-step predictions. -/

namespace SigmaRung
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaSieve (Chain later definite)
open SigmaAtlas (ZeroAt Bidegree)
open SigmaPivots (point)
open SigmaPinned (part)
variable {N L i j n m : ℕ} {a q b r : ℕ → ℕ}
variable {Y Z : Polynomial (ℤ[X])} {I : Type}
variable {M d : ℕ} {B : I → Book d ℚ}

lemma cut (e : Chain N M a q) (l : i+3≤ M) :
    Chain N 3 (part a i) (part q i) :=
  ⟨fun j _ => e.1 (i+j) (by omega),fun j _ => e.2 (i+j) (by omega)⟩

lemma run (e : Chain N M a q) : SigmaTurning.Run N M q a := by
  refine ⟨?_,e.2⟩
  intro j b
  obtain ⟨a,q,_,_,_,y,x,t⟩ := e.1 j b
  exact ⟨q,a,x,y,t⟩

def windows (B : I → Book d ℚ) (q : ℕ → ℕ) (s L : ℕ) :=
  ∀ i< L,∃ t,read (B t) (part q (s+i))

theorem pairs (d : ℕ) (I : Type) [Finite I] :
    ∃ L : ℕ,0< L ∧ ∀ᶠ N : ℕ in atTop,∀ B : I → Book d ℚ,
    ∃ S : Finset (ℕ × ℕ),S.card^25≤ N^24 ∧
    ∀ M a q,Chain N M a q → ∀ s,s+L+2≤ M → windows B q s L →
    ∃ i,s≤ i ∧ i< s+L ∧ (q i,a i)∈S := by
  let := Fintype.ofFinite I
  obtain ⟨n,h⟩ := curve d
  obtain ⟨L,o,w⟩ := SigmaAtlas.uniform (Fintype.card I*n+1)
  refine ⟨L,o,?_⟩
  filter_upwards [h,w] with N v b
  intro B
  choose Y y z using fun i => v (B i)
  obtain ⟨u,r⟩ := combine Y univ y
  rw [card_univ] at u
  obtain ⟨S,_,l,e⟩ := b _ u
  refine ⟨S,l,?_⟩
  intro M a q g s f c
  apply e M _ _ (run g) s (by omega)
  · exact (g.1 _ (by omega)).2.2.2.2.1
  · exact (g.1 _ (by omega)).2.2.2.2.1
  intro i j
  obtain ⟨t,a₀⟩ := c i j
  refine r _ _ ⟨t,mem_univ _,?_⟩
  simpa only [part,add_zero] using z t _ _ (cut (i:=s+i) g (by omega)) a₀

#print axioms cut
#print axioms run
#print axioms pairs
end
end SigmaRung

/-! The same cardinality bound holds for signed differences, with no restriction on the ambient length. -/

namespace SigmaRung
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaSieve (Chain later definite)
open SigmaAtlas (ZeroAt Bidegree)
open SigmaPivots (point)
open SigmaPinned (part)
variable {N L i j n m : ℕ} {a q b r : ℕ → ℕ}
variable {Y Z : Polynomial (ℤ[X])} {I : Type}
variable {M d : ℕ} {B : I → Book d ℚ}

def change (x : ℕ × ℕ) : ℤ × ℤ :=
  ((later x).1-(x.1:ℤ),(later x).2-(x.2:ℤ))

def diff (q a : ℕ → ℕ) (i : ℕ) : ℤ × ℤ :=
  ((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i)

theorem differences (d : ℕ) (I : Type) [Finite I] :
    ∃ L : ℕ,0< L ∧ ∀ᶠ N : ℕ in atTop,∀ B : I → Book d ℚ,
    ∃ S : Finset (ℤ × ℤ),S.card^25≤ N^24 ∧
    ∀ M a q,Chain N M a q → ∀ s,s+L+2≤ M → windows B q s L →
    ∃ i,s≤ i ∧ i< s+L ∧ diff q a i∈S := by
  obtain ⟨L,p,h⟩ := pairs d I
  refine ⟨L,p,?_⟩
  filter_upwards [h] with N w
  intro B
  obtain ⟨S,c,r⟩ := w B
  refine ⟨S.image change,(Nat.pow_le_pow_left card_image_le _).trans c,?_⟩
  intro M a q g s y b
  obtain ⟨i,e,m,t⟩ := r _ _ _ g s y b
  refine ⟨i,e,m,mem_image.mpr ⟨_,t,?_⟩⟩
  rw [change,definite (g.edge (i:=i) (by omega))]
  rfl

#print axioms differences
end
end SigmaRung

/-! Embed a plane equation for the current and next bases in the three-step format. -/

namespace SigmaRung
noncomputable section
open Filter Finset
open scoped Classical
open IntermediateField
variable {E I J : Type} [Field E] [CharZero E] {H : IntermediateField ℚ E}
variable {d : ℕ} {x : I → E} {y : E} {c w : I × Fin d → E}
variable {q : ℕ → E} {k : Fin 3}
variable {P : (Fin (d+1) × Fin (d+1)) → E}

def mono (k : Fin 3) (i : Fin (d+1)) : Powers (d+1) :=
  fun j => if j=k then i else 0

def extend (P : Fin (d+1) × Fin (d+1) → E) (k : Fin 3) (z : Powers (d+1) × Fin (d+1)) :=
  ∑ i,if z.1=mono k i then P (i,z.2) else 0

omit [CharZero E] in
lemma eval_mono (k : Fin 3) (i : Fin (d+1)) (q : ℕ → E) :
    features (d+1) q k (mono k i)=q k.val^i.val := by
  unfold features
  rw [prod_eq_single k]
  · simp [mono]
  · intro j _ h
    simp [mono,h]
  simp

omit [CharZero E] in
lemma at_slot (j : Fin (d+1)) :
    slot (extend P k) (features (d+1) q k) j =
      slot P (fun i => q k.val^i.val) j := by
  simp only [slot,extend,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp [eval_mono]

omit [CharZero E] in
lemma criterion [Fintype I] :
    zero c (frame x y) ↔ ∑ j,slot c x j*y^j.val=0 := by
  unfold zero slot frame
  simp only [sum_mul]
  apply iff_of_eq
  apply congrArg (fun t : E => t=0)
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

omit [CharZero E] in
lemma predict (h : valid P (fun i => q k.val^i.val) y) :
    valid (extend P k) (features (d+1) q k) y := by
  simpa only [valid,criterion,at_slot] using h

#print axioms eval_mono
#print axioms at_slot
#print axioms criterion
#print axioms predict
end
end SigmaRung

/-! For a fixed number of plane equations the incoming base may determine several possible outgoing primes. -/

namespace SigmaRung
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaSieve (Chain later definite)
open SigmaAtlas (ZeroAt Bidegree)
open SigmaPivots (point)
open SigmaPinned (part)
variable {N L i j n m : ℕ} {a q b r : ℕ → ℕ}
variable {Y Z : Polynomial (ℤ[X])} {I : Type}
variable {M d : ℕ} {B : I → Book d ℚ}
variable {P : I → Fin (d+1) × Fin (d+1) → ℚ}

def step (P : Fin (d+1) × Fin (d+1) → ℚ) (u v : ℕ) :=
  valid P (fun i => (u:ℚ)^i.val) (v:ℚ)

def plan (P : I → Fin (d+1) × Fin (d+1) → ℚ) (t : Fin 3 → I) : Book (d+1) ℚ :=
  fun k => extend (P (t k)) k

lemma localize {s : ℕ}
    (e : ∀ i< s+L+2,s≤ i → ∃ t,step (P t) (q i) (q (i+1))) :
    windows (plan P) q s L := by
  intro i h
  choose f v using fun j : Fin 3 => e (s+i+j.val) (by omega) (by omega)
  refine ⟨f,?_⟩
  intro k
  exact predict (q:=fun j => (q (s+i+j):ℚ)) (k:=k) (v k)

theorem rules (d j : ℕ) :
    ∃ L : ℕ,0< L ∧ ∀ᶠ N : ℕ in atTop,∀ P : Fin j → Fin (d+1) × Fin (d+1) → ℚ,
    ∃ S : Finset (ℤ × ℤ),S.card^25≤ N^24 ∧
    ∀ M a q,Chain N M a q → ∀ s,s+L≤ M →
    (∀ i< s+L,s≤ i → ∃ t,step (P t) (q i) (q (i+1))) →
    ∃ i,s≤ i ∧ i< s+L ∧ diff q a i∈S := by
  obtain ⟨L,o,h⟩ := differences (d+1) (Fin 3 → Fin j)
  refine ⟨L+2,by omega,?_⟩
  filter_upwards [h] with N w
  intro P
  obtain ⟨S,b,r⟩ := w (plan P)
  refine ⟨S,b,?_⟩
  intro M a q g s t l
  rw [← add_assoc] at t l
  obtain ⟨i,y,z,v⟩ := r _ _ _ g s t (localize l)
  exact ⟨i,y,by omega,v⟩

#print axioms localize
#print axioms rules
end
end SigmaRung
