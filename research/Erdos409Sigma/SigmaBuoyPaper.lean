import SigmaDockPaper

/-! A genuine pole is impossible for two prime tracks over the invariant rational field. -/

/-! Two distinct nonzero summands of a vanishing sum must have the same nonarchimedean size. -/

namespace SigmaBuoy
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaReed (Price)
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} {u v x y : K} {p : Price K} {d i j : ℕ}

lemma power (p : Price K) (x : K) (d : ℕ) : p.v (x^d)=p.v x^d := by
  induction d with
  | zero => rw [pow_zero,pow_zero,p.one]
  | succ d h => rw [pow_succ,p.mul,h,pow_succ]

lemma unequal (h : p.v x≠p.v y) : p.v (x-y)=max (p.v x) (p.v y) := by
  apply le_antisymm (p.sub _ _)
  have a := p.add (x-y) y
  rw [sub_add_cancel] at a
  have b := p.sub x (x-y)
  rw [sub_sub_cancel] at b
  rcases lt_or_gt_of_ne h with c|c
  · rw [max_eq_right c.le]
    exact (le_max_iff.mp b).resolve_left c.not_ge
  rw [max_eq_left c.le]
  exact (le_max_iff.mp a).resolve_right c.not_ge

lemma sum_lt {f : I → K} {s : Finset I} (b : 0< x) (w : ∀ i∈s,p.v (f i)< x) :
    p.v (∑ i∈s,f i)< x := by
  induction s using Finset.induction_on with
  | empty => rwa [sum_empty,p.zero]
  | @insert i s h ih =>
    rw [sum_insert h]
    exact (p.add _ _).trans_lt (max_lt (w i (mem_insert_self _ _))
      (ih fun j z => w j (mem_insert_of_mem z)))

lemma tie {f : I → K} {s : Finset I} {j : I} (h : j∈s) (g : f j≠0) (z : ∑ i∈s,f i=0)
    (p : Price K) : ∃ i∈s,∃ k∈s,i≠k ∧ 0< p.v (f i) ∧ p.v (f i)=p.v (f k) := by
  obtain ⟨i,w,m⟩ := s.exists_max_image (fun i => p.v (f i)) ⟨j,h⟩
  have b := (p.pos g).trans_le (m j h)
  by_contra! a
  have u := sum_lt (p:=p) (f:=f) (s:=s.erase i) b (fun k hk =>
    (m k (mem_of_mem_erase hk)).lt_of_ne (a i w k (mem_of_mem_erase hk)
      (ne_of_mem_erase hk).symm b).symm)
  rw [←add_sum_erase s f w] at z
  rw [eq_neg_of_add_eq_zero_right z,p.neg] at u
  exact u.false

#print axioms power
#print axioms unequal
#print axioms sum_lt
#print axioms tie
end
end SigmaBuoy

/-! With finitely many coefficients and exponents, a nonzero tie determines the size up to finitely many choices. -/

namespace SigmaBuoy
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaReed (Price)
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} {u v x y : K} {p : Price K} {d i j : ℕ}

def clash (a b : K) (i j : ℕ) :=
  {x : K | x≠0 ∧ i≠j ∧ 0< a*x^i ∧ a*x^i=b*x^j}

lemma left {a b : K} (h : i< j) : (clash a b i j).Finite := by
  by_cases t : b=0
  · apply Set.finite_empty.subset
    rintro x ⟨_,_,u,g⟩
    rw [t,zero_mul] at g
    exact (u.ne' g).elim
  apply (SigmaDock.finite_power (r:=a) (d:=j-i) t (by omega)).subset
  rintro x ⟨k,_,_,e⟩
  change b*x^(j-i)=a
  apply mul_right_cancel₀ (pow_ne_zero i k)
  rw [mul_assoc,←pow_add,Nat.sub_add_cancel h.le,e]

lemma both (a b : K) (i j : ℕ) : (clash a b i j).Finite := by
  rcases lt_trichotomy i j with k|k|k
  · exact left k
  · apply Set.finite_empty.subset
    rintro x ⟨_,g,_⟩
    exact (g k).elim
  apply (left (a:=b) (b:=a) k).subset
  rintro x ⟨g,u,v,w⟩
  exact ⟨g,u.symm,w ▸ v,w.symm⟩

def collisions (w : ℕ → K) (d : ℕ) :=
  ⋃ i ∈ range (d+1),⋃ j ∈ range (d+1),clash (w i) (w j) i j

lemma finite (w : ℕ → K) (d : ℕ) : (collisions w d).Finite :=
  (finite_toSet _).biUnion fun i _ => (finite_toSet _).biUnion fun j _ => both _ _ i j

lemma detect {w : ℕ → K} {f : ℕ → K} (a : x≠0) (b : f d≠0)
    (h : ∀ i∈range (d+1),p.v (f i)=w i*p.v x^i)
    (z : ∑ i∈range (d+1),f i=0) : p.v x∈collisions w d := by
  obtain ⟨i,r,j,s,k,t,u⟩ := tie (mem_range.mpr (Nat.lt_succ_self _)) b z p
  rw [h i r] at t u
  rw [h j s] at u
  exact Set.mem_biUnion r (Set.mem_biUnion s ⟨(p.pos a).ne',k,t,u⟩)

#print axioms left
#print axioms both
#print axioms finite
#print axioms detect
end
end SigmaBuoy

/-! Outside a finite set of sizes the leading coefficient of a polynomial sharing the size of a pure power must be a unit. -/

namespace SigmaBuoy
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaReed (Price)
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} {u v x y : K} {p : Price K} {d i j : ℕ}
variable {F : Type} [Field F] [Algebra F K] {L : F[X]}
local notation "ι" => algebraMap F K

def weight (p : Price K) (L : F[X]) (d i : ℕ) : K :=
  if i=d then max (p.v (ι (L.coeff d))) 1 else p.v (ι (L.coeff i))

lemma balance (l : L.natDegree≤ d) (h : aeval x L=y*x^d) :
    ∑ i∈range (d+1),(if i=d then ι (L.coeff i)-y else ι (L.coeff i))*x^i=0 := by
  have e : (∑ i∈range (d+1),ι (L.coeff i)*x^i)=y*x^d := by
    conv_rhs => rw [←h,L.as_sum_range_C_mul_X_pow' (by omega : L.natDegree< d+1)]
    simp only [map_sum,map_mul,aeval_C,map_pow,aeval_X]
  rw [sum_range_succ] at e ⊢
  rw [ite_eq_left rfl,sum_congr (s₂:=range d) (g:=fun i => ι (L.coeff i)*x^i)
    rfl (fun i t => by rw [ite_eq_right (mem_range.mp t).ne])]
  linear_combination e

lemma exceptional (a : x≠0) (l : L.natDegree≤ d) (h : aeval x L=y*x^d)
    (g : p.v y=1) (k : p.v (ι (L.coeff d))≠1) : p.v x∈collisions (weight p L d) d := by
  have t : p.v (ι (L.coeff d))≠p.v y := by rwa [g]
  apply detect a _ _ (balance l h)
  · rw [ite_eq_left rfl]
    exact mul_ne_zero (sub_ne_zero.mpr (fun e => t (congrArg p.v e))) (pow_ne_zero d a)
  intro i _
  rw [p.mul,power,weight]
  by_cases u : i=d
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl,unequal t,g]
  rw [ite_eq_right u,ite_eq_right u]

#print axioms balance
#print axioms exceptional
end
end SigmaBuoy

/-! A finite-valued auxiliary coordinate decreasing at every nontrivial regular move forces finitely many sizes. -/

namespace SigmaBuoy
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaReed (Price)
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} {u v x y : K} {p : Price K} {d i j : ℕ}

def layer (x r : ℕ → K) (z : K) := {u | ∃ i,r i=z ∧ x i=u}

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma collect {x r : ℕ → K} {J : Set K} (h : J.Finite)
    (w : ∀ z∈J,(layer x r z).Finite) :
    {u | ∃ i,r i∈J ∧ x i=u}.Finite := by
  apply (h.biUnion w).subset
  rintro _ ⟨i,g,rfl⟩
  exact Set.mem_biUnion g ⟨i,rfl,rfl⟩

omit [IsStrictOrderedRing K] in
lemma levels (x r m : ℕ → K) {E : Set K} (e : E.Finite)
    (h : (Set.range r).Finite) (g : (Set.range m).Finite)
    (w : ∀ i,x (i+1)=m i*x i)
    (b : ∀ i,x i∉E → x (i+1)∉E → r i≤ r (i+1) →
      x i=x (i+1) ∧ r i=r (i+1)) : (Set.range x).Finite := by
  let bad := {z ∈ Set.range r | (layer x r z).Infinite}
  by_cases a : bad.Nonempty
  · obtain ⟨z,⟨_,t⟩,k⟩ := (h.subset (show bad⊆Set.range r from fun _ j => j.1)).exists_maximal a
    let J := {v∈Set.range r | z< v}
    have y : J.Finite := h.subset fun _ j => j.1
    have u : ∀ v∈J,(layer x r v).Finite :=
      fun v j => Classical.byContradiction fun l => j.2.not_ge (k ⟨j.1,l⟩ j.2.le)
    have f := e.union (collect y u)
    have p := (e.insert (x 0)).union ((g.prod f).image (fun t => t.1*t.2))
    exfalso
    apply t
    apply p.subset
    rintro _ ⟨i,l,rfl⟩
    induction i with
    | zero => exact Or.inl (Or.inl rfl)
    | succ i ih =>
      by_cases d : x (i+1)∈E
      · exact Or.inl (Or.inr d)
      by_cases q : x i∈E
      · exact Or.inr ⟨(m i,x i),⟨⟨i,rfl⟩,Or.inl q⟩,(w i).symm⟩
      rcases le_or_gt (r i) (r (i+1)) with j|j
      · obtain ⟨s,o⟩ := b i q d j
        rw [←s]
        exact ih (o.trans l)
      rw [l] at j
      exact Or.inr ⟨(m i,x i),⟨⟨i,rfl⟩,Or.inr ⟨i,⟨⟨i,rfl⟩,j⟩,rfl⟩⟩,(w i).symm⟩
  apply (collect (x:=x) h (fun z l => Classical.byContradiction fun t => a ⟨z,l,t⟩)).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨i,⟨i,rfl⟩,rfl⟩

#print axioms collect
#print axioms levels
end
end SigmaBuoy

/-! Away from finitely many displacement sizes both the pole and the coefficient at infinity are units. -/

namespace SigmaBuoy
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaReed (Price)
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} {u v x y : K} {p : Price K} {d i j : ℕ}
variable {F : Type} [Field F] [Algebra F K] {L : F[X]}
local notation "ι" => algebraMap F K
open SigmaDock (delta shifted Path Stable center upper residue)
open SigmaRail (phi)
variable [CharZero F] {G : ℕ → RatFunc F} {M B : ℕ → F} {A Q : ℕ → K}

def Good (p : Price K) (d : ℕ) (s : RatFunc F) :=
  p.v (ι (center s))=1 ∧ p.v (ι (upper d s))=1

lemma regular (c : Path G M B Q A) (s : Stable G M B d) (g : 0< d)
    (a : ∀ i,p.v (A i)=1) (q : ∀ i,p.v (Q i)=1) :
    ∃ E : Set K,E.Finite ∧ ∀ i,p.v (delta (G i) (Q i))∉E → Good p d (G i) := by
  let T := fun t : RatFunc F => insert (max 1 (p.v (ι (center t))))
    (collisions (weight p (shifted t) d) d)
  refine ⟨⋃ t ∈ Set.range G,T t,c.finite.biUnion (fun t _ => (finite _ _).insert _),?_⟩
  intro i k
  have y : p.v (delta (G i) (Q i))∉T (G i) :=
    fun h => k (Set.mem_biUnion (Set.mem_range_self i) h)
  constructor
  · by_contra r
    apply y
    left
    have b : p.v (Q i)≠p.v (ι (center (G i))) := by rw [q];exact Ne.symm r
    change p.v (Q i-ι (center (G i)))=_
    rw [unequal b,q]
  by_contra r
  obtain ⟨t,w,l⟩ := SigmaDock.shifted_bound c s g i
  apply y
  right
  exact exceptional (SigmaDock.delta_ne (c.free i) _) t l (a i) (by rw [w];exact r)

omit [CharZero F] in
lemma simple (p : Price K) {y : F} (w : p.v (ι y)=1) : p.v (ι ((phi F).eval y)) ≤ 1 := by
  rw [phi,eval_add,eval_add,eval_pow,eval_X,eval_one,map_add,map_add,map_pow,map_one]
  apply (p.add _ _).trans
  rw [p.one]
  apply max_le _ le_rfl
  apply (p.add _ _).trans
  rw [power,w,one_pow,max_self]

#print axioms regular
#print axioms simple
end
end SigmaBuoy

/-! A regular step cannot increase the residue size and equality makes the slope a unit. -/

namespace SigmaBuoy
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaReed (Price)
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} {u v x y : K} {p : Price K} {d i j : ℕ}
variable {F : Type} [Field F] [Algebra F K] {L : F[X]}
local notation "ι" => algebraMap F K
open SigmaDock (delta shifted Path Stable center upper residue)
open SigmaRail (phi)
variable [CharZero F] {G : ℕ → RatFunc F} {M B : ℕ → F} {A Q : ℕ → K}

lemma slope (c : Path G M B Q A) (s : Stable G M B d) (g : 0< d)
    (u : Good p d (G i)) (v : Good p d (G (i+1))) : p.v (ι (M i))≤1 := by
  have l := congrArg (fun z => p.v (ι z)) (SigmaDock.upper_step c s g i)
  rw [map_mul,map_pow,p.mul,power,v.2,one_mul,map_add,map_one] at l
  have y := l.trans_le (p.add _ _)
  rw [u.2,p.one,max_self] at y
  nlinarith

lemma down (c : Path G M B Q A) (s : Stable G M B d) (g : 0< d)
    (u : Good p d (G i)) (v : Good p d (G (i+1))) :
    p.v (ι (residue (G (i+1)))) ≤ p.v (ι (M i))^d*p.v (ι (residue (G i))) := by
  have h := congrArg (fun z => p.v (ι z)) (SigmaDock.lower_step c s g i)
  rw [map_mul,map_pow,p.mul,power,v.1,one_pow,mul_one,map_mul,p.mul,map_mul,
    map_pow,p.mul,power] at h
  rw [h]
  exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg (p.nn _) _) (p.nn _)) (simple p u.1)

lemma hold (c : Path G M B Q A) (s : Stable G M B d) (g : 0< d)
    (u : Good p d (G i)) (v : Good p d (G (i+1)))
    (e : p.v (ι (residue (G i))) ≤ p.v (ι (residue (G (i+1))))) :
    p.v (ι (M i))=1 ∧ p.v (ι (residue (G i)))=p.v (ι (residue (G (i+1)))) := by
  have h := down c s g u v
  have k := p.pos ((map_ne_zero (ι)).mpr (SigmaDock.residue_ne c s g i))
  have t : p.v (ι (M i))=1 := by
    apply (slope c s g u v).eq_of_not_lt
    intro w
    exact (e.trans h).not_gt (mul_lt_of_lt_one_left k (pow_lt_one₀ (p.nn _) w g.ne'))
  rw [t,one_pow,one_mul] at h
  exact ⟨t,e.antisymm h⟩

#print axioms slope
#print axioms down
#print axioms hold
end
end SigmaBuoy

/-! Every nonarchimedean size which is one on both input sequences takes only finitely many displacement values. -/

namespace SigmaBuoy
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaReed (Price)
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} {u v x y : K} {p : Price K} {d i j : ℕ}
variable {F : Type} [Field F] [Algebra F K] {L : F[X]}
local notation "ι" => algebraMap F K
open SigmaDock (delta shifted Path Stable center upper residue)
open SigmaRail (phi)
variable [CharZero F] {G : ℕ → RatFunc F} {M B : ℕ → F} {A Q : ℕ → K}

theorem values (c : Path G M B Q A) (s : Stable G M B d) (g : 0< d)
    (a : ∀ i,p.v (A i)=1) (q : ∀ i,p.v (Q i)=1) :
    (Set.range (fun i => p.v (delta (G i) (Q i)))).Finite := by
  obtain ⟨E,e,h⟩ := regular c s g a q
  let r := fun t : RatFunc F => p.v (ι (residue t))
  let m := fun x : F => p.v (ι x)
  have w (i) : p.v (delta (G (i+1)) (Q (i+1))) =
      m (M i)*p.v (delta (G i) (Q i)) := by
    rw [SigmaDock.delta_step c s g,p.mul]
  refine levels _ (r ∘ G) (m ∘ M) e (by rw [Set.range_comp];exact c.finite.image r)
    (by rw [Set.range_comp];exact c.slopes.image m) w ?_
  intro i t z u
  obtain ⟨y,x⟩ := hold c s g (h i t) (h _ z) u
  refine ⟨?_,x⟩
  rw [w,show m (M i)=1 from y,one_mul]

#print axioms values
end
end SigmaBuoy

/-! Prefix sums from finitely many slopes in a field are distinguished by finitely many linear tests. -/

namespace SigmaBuoy
noncomputable section
open Finset
open scoped Classical
variable {K I D : Type} [Field K] {m : ℕ → I} {c : I → K}

def total (m : ℕ → I) (c : I → K) (i : ℕ) := ∑ j∈range i,c (m j)

lemma span {T : Set (I → K)} {i j : ℕ} (h : ∀ c∈T,total m c i=total m c j)
    (w : c∈Submodule.span K T) : total m c i=total m c j := by
  induction w using Submodule.span_induction with
  | mem x p => exact h x p
  | zero => simp [total]
  | add x y _ _ p q => simp only [total,Pi.add_apply,sum_add_distrib] at *;rw [p,q]
  | smul a x _ p => simp only [total,Pi.smul_apply,smul_eq_mul,←mul_sum] at *;rw [p]

lemma follows {J : Type} [Nonempty D] {q : ℕ → J} {x : ℕ → D}
    (w : (Set.range q).Finite) (e : ∀ i j,q i=q j → x i=x j) : (Set.range x).Finite := by
  obtain ⟨f,g⟩ := (Function.factorsThrough_iff (f:=q) x).mp (fun {i j} h => e i j h)
  rw [g,Set.range_comp]
  exact w.image f

lemma profiles [Nonempty D] [Finite I] (x : ℕ → D) (S : Set (I → K))
    (w : ∀ c∈S,(Set.range (total m c)).Finite)
    (e : ∀ i j,(∀ c∈S,total m c i=total m c j) → x i=x j) : (Set.range x).Finite := by
  obtain ⟨T,h,_,k,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn K S
  let p := fun n => fun f : T => total m f.val n
  have b : (Set.range p).Finite := by
    apply (Set.Finite.pi' (fun f : T => w f.val (h f.property))).subset
    rintro _ ⟨n,rfl⟩ f
    exact ⟨n,rfl⟩
  apply follows b
  intro i j t
  apply e
  intro c g
  exact span (T:=T) (fun f y => congrFun t ⟨f,y⟩) (by rw [k];exact Submodule.subset_span g)

#print axioms span
#print axioms follows
#print axioms profiles
end
end SigmaBuoy

/-! Take additive prime orders in the ordered ultrapower, preserving the level sets of the nonzero norm. -/

namespace SigmaBuoy
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R U Price gauge place gauge_coe)
open SigmaQuay (fieldOf)
variable {v : Ultrafilter ℕ} {P N τ : ℕ → ℕ} {x y : R v}
local notation "D" => fieldOf v τ

def ord (P : ℕ → ℕ) (x : R v) : R v :=
  Germ.map₂ (fun p r => (padicValRat p r:ℚ)) (P:U v ℕ) x

lemma nonzero {a : ℕ → ℚ} (h : (a:R v)≠0) : ∀ᶠ n in v,a n≠0 := by
  apply Ultrafilter.eventually_not.mpr
  intro z
  exact h ((Germ.coe_eq.mpr z).trans Germ.coe_zero)

lemma plus (e : ∀ᶠ i in v,(P i).Prime) (h : x≠0) (k : y≠0) :
    ord P (x*y)=ord P x+ord P y := by
  induction x using Germ.inductionOn with | _ a =>
  induction y using Germ.inductionOn with | _ b =>
  rw [←Germ.coe_mul]
  change ((fun n => (padicValRat (P n) (a n*b n):ℚ)):R v)=
    ((fun n => (padicValRat (P n) (a n):ℚ)):R v)+((fun n => (padicValRat (P n) (b n):ℚ)):R v)
  rw [←Germ.coe_add,Germ.coe_eq]
  filter_upwards [e,nonzero h,nonzero k] with n p u w
  have : Fact (P n).Prime := ⟨p⟩
  rw [Pi.add_apply,padicValRat.mul u w,Int.cast_add]

lemma iff_norm (e : ∀ᶠ i in v,(P i).Prime) (h : x≠0) (k : y≠0) :
    ord P x=ord P y ↔ gauge P x=gauge P y := by
  induction x using Germ.inductionOn with | _ a =>
  induction y using Germ.inductionOn with | _ b =>
  change ((fun n => (padicValRat (P n) (a n):ℚ)):R v)=
    ((fun n => (padicValRat (P n) (b n):ℚ)):R v) ↔ _
  rw [Germ.coe_eq,gauge_coe,gauge_coe,Germ.coe_eq]
  have t (n) (p : (P n).Prime) (u : a n≠0) (w : b n≠0) :
      (padicValRat (P n) (a n):ℚ)=padicValRat (P n) (b n) ↔
      padicNorm (P n) (a n)=padicNorm (P n) (b n) := by
    have y : 1<(P n:ℚ) := by exact_mod_cast p.one_lt
    rw [padicNorm.eq_zpow_of_nonzero u,padicNorm.eq_zpow_of_nonzero w,
      (zpow_right_strictMono₀ y).injective.eq_iff,neg_inj,Int.cast_inj]
  constructor
  · intro l
    filter_upwards [e,nonzero h,nonzero k,l] with n p u w z
    exact (t n p u w).mp z
  intro l
  filter_upwards [e,nonzero h,nonzero k,l] with n p u w z
  exact (t n p u w).mpr z

#print axioms nonzero
#print axioms plus
#print axioms iff_norm
end
end SigmaBuoy

/-! A nontrivial ratio of invariant rational representatives is detected by an invariant prime. -/

namespace SigmaBuoy
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R U Price gauge place gauge_coe)
open SigmaQuay (fieldOf)
variable {v : Ultrafilter ℕ} {P N τ : ℕ → ℕ} {x y : R v}
local notation "D" => fieldOf v τ

lemma below {p : ℕ} {a : ℚ} (h : p.Prime) (w : padicNorm p a=1) : ¬p∣a.den := by
  have : Fact p.Prime := ⟨h⟩
  intro k
  have r : ¬p∣a.num.natAbs := fun g =>
    h.not_dvd_one (a.reduced.gcd_eq_one ▸ Nat.dvd_gcd g k)
  conv_lhs at w => arg 2;rw [←Rat.num_div_den a]
  rw [padicNorm.div,(padicNorm.int_eq_one_iff _).mpr (by rwa [Int.natCast_dvd]),
    one_div,inv_eq_one] at w
  exact (padicNorm.nat_eq_one_iff _).mp w k

lemma probe (a : ℚ) : ∃ p : ℕ,p.Prime ∧ (a≠0 → padicNorm p a=1 → a^2=1) := by
  by_cases h : a^2=1
  · exact ⟨2,Nat.prime_two,fun _ _ => h⟩
  obtain ⟨p,f,w⟩ := SigmaTone.denom_prime a h
  have : Fact p.Prime := ⟨f⟩
  refine ⟨p,f,fun k u => ?_⟩
  have t : padicNorm p a⁻¹=1 := by
    rw [←one_div,padicNorm.div,padicNorm.one,u,div_one]
  exact ((w k).elim (below f u) (below f t)).elim

def Invariant (τ P : ℕ → ℕ) := (∀ n,P (τ n)=P n) ∧ ∀ n,(P n).Prime

lemma detect_unit (m : x∈D) (h : x≠0) (z : ∀ P,Invariant τ P → gauge P x=1) : x^2=1 := by
  obtain ⟨a,u,rfl⟩ := m
  choose f g w using probe
  have l := z (f ∘ a) ⟨fun n => by simp only [Function.comp_apply,u n],fun _ => g _⟩
  rw [gauge_coe,←Germ.coe_one,Germ.coe_eq] at l
  rw [←Germ.coe_pow,←Germ.coe_one,Germ.coe_eq]
  filter_upwards [nonzero h,l] with n s t
  exact w _ s t

#print axioms below
#print axioms probe
#print axioms detect_unit
end
end SigmaBuoy

/-! The order along a multiplicative walk is a prefix sum in the orders of the finitely many slopes. -/

namespace SigmaBuoy
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R U Price gauge place gauge_coe)
open SigmaQuay (fieldOf)
variable {v : Ultrafilter ℕ} {P N τ : ℕ → ℕ} {x y : R v}
local notation "D" => fieldOf v τ
variable {I : Type} {m : ℕ → I} {w : I → fieldOf v τ} {z : ℕ → R v}

structure Walk (w : I → fieldOf v τ) (m : ℕ → I) (z : ℕ → R v) : Prop where
  nz : ∀ i,z i≠0
  step : ∀ i,z (i+1)=(w (m i):R v)*z i
  sizes : ∀ P,Invariant τ P → (Set.range fun i => gauge P (z i)).Finite

lemma Walk.ratio (h : Walk w m z) (i j : ℕ) : z i/z j∈D := by
  have a (n : ℕ) : z n/z 0∈D := by
    induction n with
    | zero => rw [div_self (h.nz 0)];exact (D).one_mem
    | succ n k =>
      rw [h.step,mul_div_assoc]
      exact (D).mul_mem (w _).property k
  have t := (D).div_mem (a i) (a j)
  rwa [div_div_div_cancel_right₀ (h.nz _)] at t

def row (w : I → fieldOf v τ) (P : ℕ → ℕ) (t : I) := ord P (w t:R v)

lemma Walk.prefix_sum (h : Walk w m z) (e : Invariant τ P) (i : ℕ) :
    total m (row w P) i=ord P (z i)-ord P (z 0) := by
  induction i with
  | zero => simp [total]
  | succ i k =>
    have u : (w (m i):R v)≠0 := left_ne_zero_of_mul ((h.step i) ▸ h.nz (i+1))
    rw [total,sum_range_succ,←total,k,h.step,plus (Eventually.of_forall e.2) u (h.nz i),row]
    ring

lemma Walk.finite (h : Walk w m z) (e : Invariant τ P) :
    (Set.range (total m (row w P))).Finite := by
  apply follows (h.sizes P e)
  intro i j a
  rw [h.prefix_sum e,h.prefix_sum e,(iff_norm (Eventually.of_forall e.2) (h.nz i) (h.nz j)).mpr a]

#print axioms Walk.ratio
#print axioms Walk.prefix_sum
#print axioms Walk.finite
end
end SigmaBuoy

/-! Finite ranges at all invariant primes force a finite range of actual displacements. -/

namespace SigmaBuoy
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R U Price gauge place gauge_coe)
open SigmaQuay (fieldOf)
variable {v : Ultrafilter ℕ} {P N τ : ℕ → ℕ} {x y : R v}
local notation "D" => fieldOf v τ
variable {I : Type} {m : ℕ → I} {w : I → fieldOf v τ} {z : ℕ → R v}

lemma Walk.squares [Finite I] (h : Walk w m z) : (Set.range fun i => z i^2).Finite := by
  apply profiles (m:=m) _ (row w '' {P | Invariant τ P})
  · rintro _ ⟨P,e,rfl⟩
    exact h.finite e
  intro i j e
  apply (div_eq_one_iff_eq (pow_ne_zero _ (h.nz j))).mp
  rw [←div_pow]
  apply detect_unit (h.ratio i j) (div_ne_zero (h.nz i) (h.nz j))
  intro P a
  have k := e _ ⟨P,a,rfl⟩
  rw [h.prefix_sum a,h.prefix_sum a,sub_left_inj] at k
  have b : ∀ᶠ n in v,(P n).Prime := Eventually.of_forall a.2
  have t := (iff_norm b (h.nz i) (h.nz j)).mp k
  change (place v b).v (z i/z j)=1
  rw [(place v b).div,show (place v b).v (z i)=(place v b).v (z j) from t,
    div_self ((place v b).pos (h.nz j)).ne']

theorem Walk.range [Finite I] (h : Walk w m z) : (Set.range z).Finite := by
  apply (h.squares.biUnion (fun t _ =>
    SigmaDock.finite_power (r:=t) (one_ne_zero (α:=R v)) (by decide : 0<2))).subset
  rintro _ ⟨i,rfl⟩
  exact Set.mem_biUnion (Set.mem_range_self (f:=fun j => z j^2) i) (one_mul _)

#print axioms Walk.squares
#print axioms Walk.range
end
end SigmaBuoy

/-! A prime outside the invariant coefficient field is a unit at every invariant prime. -/

namespace SigmaBuoy
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R U Price gauge place gauge_coe)
open SigmaQuay (fieldOf)
variable {v : Ultrafilter ℕ} {P N τ : ℕ → ℕ} {x y : R v}
local notation "D" => fieldOf v τ
open SigmaTone (ofNat)
open SigmaDock (Path Stable delta)
variable {G : ℕ → RatFunc (fieldOf v τ)} {M B : ℕ → fieldOf v τ} {Q A : ℕ → R v} {d : ℕ}

def Prime (x : R v) := ∃ a : ℕ → ℕ,(∀ᶠ n in v,(a n).Prime) ∧ ofNat v a=x

lemma unit (h : Prime x) (e : Invariant τ P) (z : ∀ t : D,x≠(t:R v)) :
    gauge P x=1 := by
  obtain ⟨a,k,rfl⟩ := h
  have f : ofNat v P∈D := ⟨fun n => (P n:ℚ),fun n => congrArg _ (e.1 n),rfl⟩
  have w : ∀ᶠ n in v,a n≠P n :=
    Ultrafilter.eventually_not.mpr (fun y => z ⟨_,f⟩ (SigmaQuay.eq_at.mpr y))
  rw [ofNat,gauge_coe,←Germ.coe_one,Germ.coe_eq]
  filter_upwards [k,w] with n b d
  have : Fact (P n).Prime := ⟨e.2 n⟩
  exact (padicNorm.nat_eq_one_iff _).mpr
    (fun t => d ((Nat.prime_dvd_prime_iff_eq (e.2 n) b).mp t).symm)

set_option maxHeartbeats 600000 in
theorem polynomial (c : Path G M B Q A) (s : Stable G M B d)
    (u : ∀ i,Prime (A i)) (r : ∀ i,Prime (Q i)) : d=0 := by
  by_contra y
  have g := Nat.pos_of_ne_zero y
  let m : ℕ → Set.range M := fun i => ⟨M i,i,rfl⟩
  let w := fun z : Set.range M => z.val
  let z := fun i => delta (G i) (Q i)
  have k : Walk w m z := by
    refine ⟨fun i => SigmaDock.delta_ne (c.free i) _,fun i => SigmaDock.delta_step c s g i,?_⟩
    intro P t
    have b : ∀ᶠ n in v,(P n).Prime := Eventually.of_forall t.2
    exact values (p:=place v b) c s g (fun i => unit (u i) t (SigmaDock.outside c s g i))
      (fun i => unit (r i) t (SigmaDock.not_constant c i))
  let : Finite (Set.range M) := c.slopes
  apply c.infinite
  apply ((k.range.prod c.finite).image (fun t => t.1+algebraMap D (R v) (SigmaDock.center t.2))).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨(z i,G i),⟨⟨i,rfl⟩,⟨i,rfl⟩⟩,sub_add_cancel _ _⟩

#print axioms unit
#print axioms polynomial
end
end SigmaBuoy
