import SigmaArcAll

/-! A polynomial over the small support field has rational representatives on short lists. Its degree bound survives passage back to individual samples. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

variable {w : Scale}

lemma listed_sum {α : Type} (s : Finset α) (F : α → w.Index → ℚ[X])
    (l : ∀ i,Listed w (F i)) : Listed w (fun t => ∑ i ∈ s,F i t) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Listed.of_index w (fun _ => 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (l i).join ih (·+·)

theorem lift_graph (x : w.Index → ℤ) (P : w.K[X]) :
    ∃ g : w.Index → ℚ[X],Listed w g ∧ (∀ t,(g t).natDegree≤ P.natDegree) ∧
      rational w (fun t => (g t).eval (x t:ℚ))=aeval (integer w x) P := by
  choose c e l using fun i => list_rep (P.coeff i).property
  let A := range (P.natDegree+1)
  let F (i : ℕ) (t : w.Index) := C (c i t)*X^i
  refine ⟨fun t => ∑ i ∈ A,F i t,listed_sum A F (fun i =>
    (l i).comp (fun a => C a*X^i)),?_,?_⟩
  · intro t
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow i).le.trans
      (Nat.le_of_lt_succ (mem_range.mp hi)))
  let v : w.Index → ℚ := fun t => ↑(x t)
  have u : (fun t => (∑ i ∈ A,F i t).eval (x t:ℚ)) =
      ∑ i ∈ A,c i*v^i := by
    funext t
    simp [F,v,eval_finsetSum,Finset.sum_apply]
  rw [u,map_sum]
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,map_pow,e,show rational w v=integer w x from (cast_lift x).symm,
    map_mul,map_pow,aeval_C,aeval_X]
  rfl

#print axioms listed_sum
#print axioms lift_graph
end
end SigmaMoving

/-! A wide packet giving two determinant relations contains many points on one polynomial of prescribed degree. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

variable {d m n B p h : ℕ}

variable {w : Scale} {x y : w.Index → ℤ}

def Sparse {α : Type} [Fintype α] (d m : ℕ) (x y : α → ℤ) : Prop :=
  ∀ P : ℚ[X],P.natDegree< m →
    (univ.filter (fun j => P.eval (x j:ℚ)=(y j:ℚ))).card≤ d

lemma not_sparse (u : ∀ i,Function.Injective (fibre x i))
    (a : HasSize w 42 x) (b : HasSize w 75 y)
    (f : ∀ i,Vanish 40 2 (fibre x i) (fibre y i))
    (g : ∀ i,Vanish n m (fibre y i) (fibre x i))
    (r : ∀ i,Sparse d m (fibre x i) (fibre y i)) : False := by
  have s := outside (f:=x) u
  have t := w.closed.trans (int_mem x) s
  obtain ⟨P,e⟩ := (descent a b f).linear w.closed (int_mem x) s (int_mem y)
  have v := (descent b a g).degree t P e
  obtain ⟨G,⟨A,z,l⟩,h,k⟩ := lift_graph x P
  let M (i : ℕ) (Q : ℚ[X]) := if Q.natDegree< m then
    univ.filter (fun j => Q.eval (fibre x i j:ℚ)=(fibre y i j:ℚ)) else ∅
  have j : Slow w (fun i => ((A i).biUnion (fun Q => (M i Q).image (fibre x i))).card) := by
    apply z.union (fun i Q => (M i Q).image (fibre x i))
    intro p _
    refine ⟨d^p,fun i Q _ => ?_⟩
    have q : (M i Q).card≤ d := by
      unfold M
      split
      · next e => exact r i Q e
      simp
    exact (Nat.pow_le_pow_left (card_image_le.trans q) p).trans (Nat.le_mul_of_pos_right _ (by have := w.two i;omega))
  apply excludes _ j x u
  filter_upwards [l,rat_eq.mp (k.trans (e.trans (cast_lift y)))] with i hi eq
  refine mem_biUnion.mpr ⟨_,hi,mem_image.mpr ⟨i.2,?_,rfl⟩⟩
  simp only [M,(h i).trans_lt v,↓reduceIte]
  exact mem_filter.mpr ⟨mem_univ _,eq⟩

#print axioms not_sparse
end
end SigmaMoving

/-! At most the square root of the scale many distinct inputs avoid all polynomial branches inside one residue class. Three width choices reach lines, quadratics and cubics. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

variable {d m n B p h : ℕ}

variable {v l : ℕ}

structure Width (v m : ℕ) : Prop where
  high : v≤75
  pos : 0<30*m
  small : 30*m≤120
  weight_lt : v*m*weight 30+42*30*weight m<22*weight (30*m)

lemma narrow : Width 42 2 := by constructor <;> decide
lemma medium : Width 50 3 := by constructor <;> decide
lemma wide : Width 75 4 := by constructor <;> decide

structure Class (B d v m p : ℕ) {α : Type} [Fintype α] (x y : α → ℤ) : Prop where
  inj : Function.Injective x
  one : ∀ i,|x i|≤(B:ℤ)^42
  two : ∀ i,|y i|≤(B:ℤ)^v
  patch : Patch B p x
  trace : Trace p x y
  avoid : Sparse d m x y

theorem packet (d : ℕ) (e : Width v m) :
    ∃ T : ℕ,∀ B≥ T,∀ p n : ℕ,∀ x y : Fin n → ℤ,Class B d v m p x y → n^2< B := by
  by_contra! k
  choose b l p n x y c s using fun i => k (i+2)
  let w : Scale := ⟨b,b,n,l,fun i => by have := l i;omega,
    fun i => Nat.le_self_pow (by decide) _,s⟩
  let X : w.Index → ℤ := fun i => x i.1 i.2
  let Y : w.Index → ℤ := fun i => y i.1 i.2
  have large (i : ℕ) (j : Fin (n i)) : |y i j|≤(b i:ℤ)^75 :=
    ((c i).two j).trans (pow_le_pow_right₀ (by have := l i;omega) e.high)
  exact not_sparse (w:=w) (x:=X) (y:=Y) (n:=30) (fun i => (c i).inj)
    (fun i => (c i.1).one i.2) (fun i => large i.1 i.2)
    (fun i => (c i).patch.small (Trace.param _ _) (c i).trace (c i).one (large i))
    (fun i => (c i).patch.test (c i).trace (Trace.param _ _) (c i).two
      (c i).one e.pos e.small e.weight_lt)
    (fun i => (c i).avoid)

#print axioms narrow
#print axioms medium
#print axioms wide
#print axioms packet
end
end SigmaMoving

/-! Polynomial lifts modulo all powers determine an ordinary integer output uniquely. This allows several branches over the same input before partitioning. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

open SigmaLinear (Family Param value slope spec residue Batch Simple Box)
variable {d m n B p h v k L : ℕ}
variable {Q : Family d} {W : ℤ → Fin d → ℤ}
variable {T U : Finset (ℕ × ℕ)}

def Matches (P : ℚ[X]) (z : ℕ × ℕ) := P.eval (z.1:ℚ)=(z.2:ℚ)

def Few (L m : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  ∀ P : ℚ[X],P.natDegree< m → ∀ U⊆T,(∀ z∈U,Matches P z) → U.card≤ L

lemma Few.subset (g : Few L m T) (s : U⊆T) : Few L m U :=
  fun P e _ h => g P e _ (h.trans s)

def Sizes (B v : ℕ) (z : ℕ × ℕ) : Prop :=
  z.1≤ B^42 ∧ z.2≤ B^v

lemma determined {α : Type} {x y : α → ℤ} (u : Trace p x y) (a : 1< p)
    {i j : α} (e : x i=x j) : y i=y j := by
  by_contra b
  obtain ⟨n,t⟩ := pow_unbounded_of_one_lt (y j-y i).natAbs a
  obtain ⟨F,h⟩ := u n
  have l := h i
  rw [e] at l
  have k := Int.modEq_iff_dvd.mp (l.symm.trans (h j))
  rw [←Nat.cast_pow,Int.natCast_dvd] at k
  exact t.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm b))) k)

lemma make_class {f : Fin n → ℕ × ℕ}
    (inj : Function.Injective f) (e : ∀ i,f i∈T)
    (h : ∀ z∈T,Sizes B v z) (g : Few L m T)
    (pp : 1< p) (u : Patch B p (fun i => (↑(f i).1:ℤ)))
    (r : Trace p (fun i => (↑(f i).1:ℤ)) (fun i => (↑(f i).2:ℤ))) :
    Class B L v m p (fun i => (↑(f i).1:ℤ)) (fun i => (↑(f i).2:ℤ)) := by
  constructor
  · intro i j eq
    have eq' := determined r pp eq
    apply inj
    exact Prod.ext (Nat.cast_injective (R:=ℤ) eq) (Nat.cast_injective (R:=ℤ) eq')
  · intro i
    simpa using (show ((f i).1:ℤ)≤(B:ℤ)^42 by exact_mod_cast (h _ (e i)).1)
  · intro i
    simpa using (show ((f i).2:ℤ)≤(B:ℤ)^v by exact_mod_cast (h _ (e i)).2)
  · exact u
  · exact r
  intro P l
  simp only [Int.cast_natCast]
  rw [←card_image_of_injective _ inj]
  apply g P l
  · intro z k
    obtain ⟨i,_,rfl⟩ := mem_image.mp k
    exact e i
  intro z k
  obtain ⟨i,a,rfl⟩ := mem_image.mp k
  exact (mem_filter.mp a).2

#print axioms Few.subset
#print axioms determined
#print axioms make_class
end
end SigmaMoving

/-! All parameters may depend polynomially on the first coordinate. An anchored residue selects a list of at most the degree many simple roots. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

open SigmaLinear (Family Param value slope spec residue Batch Simple Box)
variable {d m n B p h v k L : ℕ}
variable {Q : Family d} {W : ℤ → Fin d → ℤ}
variable {T U : Finset (ℕ × ℕ)}

def Parameters (W : ℤ → Fin d → ℤ) : Prop :=
  ∀ i,∃ P : ℤ[X],∀ x,W x i=P.eval x

lemma Parameters.trace {α : Type} (a : Parameters W) (p : ℕ) (t : α → ℤ)
    (i : Fin d) : Trace p t (fun j => W (t j) i) := by
  obtain ⟨P,e⟩ := a i
  intro n
  exact ⟨P,fun j => by rw [←e]⟩

lemma Parameters.same (a : Parameters W) {x y : ℕ} (b : (x:ZMod p)=y) (i : Fin d) :
    (W x i:ZMod p)=W y i := by
  have t := a.trace p (fun j : ℕ => (j:ℤ)) i
  exact t.fixed (i:=x) (j:=y) (by simpa using b)

structure Regular (Q : Family d) (W : ℤ → Fin d → ℤ) (p : ℕ) (z : ℕ × ℕ) : Prop where
  eq : value Q (W z.1) z.2=0
  unit : ¬(p:ℤ)∣slope Q (W z.1) z.2

def polyAt (Q : Family d) (W : ℤ → Fin d → ℤ) (p x : ℕ) :=
  residue Q (fun i => (W x i:ZMod p))

lemma Regular.simple {z : ℕ × ℕ} (b : Regular Q W p z)
    (a : Parameters W) {x : ℕ} (e : (z.1:ZMod p)=x) :
    (polyAt Q W p x).eval (z.2:ZMod p)=0 ∧
    (polyAt Q W p x).derivative.eval (z.2:ZMod p)≠0 := by
  obtain ⟨u,v⟩ := SigmaLinear.reduce_pair (w:=W z.1)
    (u:=fun i => (W x i:ZMod p)) Q (a.same e) (show ((z.2:ℤ):ZMod p)=z.2 by simp)
  unfold polyAt
  rw [←u,←v,b.eq,Int.cast_zero]
  exact ⟨rfl,mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp b.unit⟩

lemma Regular.root [Fact p.Prime] {z : ℕ × ℕ} (b : Regular Q W p z)
    (a : Parameters W) {x : ℕ} (e : (z.1:ZMod p)=x) :
    (z.2:ZMod p)∈(polyAt Q W p x).roots.toFinset := by
  obtain ⟨q,r⟩ := b.simple a e
  have t : polyAt Q W p x≠0 := by
    intro h
    rw [h,map_zero,eval_zero] at r
    exact r rfl
  exact Multiset.mem_toFinset.mpr ((mem_roots t).mpr q)

#print axioms Parameters.trace
#print axioms Parameters.same
#print axioms Regular.simple
#print axioms Regular.root
end
end SigmaMoving

/-! Transfer the finite packet bound to all points above one simple root and a prescribed input residue. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

open SigmaLinear (Family Param value slope spec residue Batch Simple Box)
variable {d m n B p h v k L : ℕ}
variable {Q : Family d} {W : ℤ → Fin d → ℤ}
variable {T U : Finset (ℕ × ℕ)}

structure RangeOK (B L v m : ℕ) : Prop where
  large : 1< B
  fact : Nat.factorial 120< B
  test : ∀ p n : ℕ,∀ x y : Fin n → ℤ,Class B L v m p x y → n^2< B

theorem ready (L : ℕ) (e : Width v m) :
    ∀ᶠ B : ℕ in atTop,RangeOK B L v m := by
  obtain ⟨T,k⟩ := packet L e
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (Nat.factorial 120),
    eventually_gt_atTop 1] with B l h t
  exact ⟨t,h,k B l⟩

lemma local_bound [Fact p.Prime] (r : RangeOK B L v m) (b : B^22≤ p)
    (u : Parameters W) (s : ∀ z∈T,Sizes B v z) (f : Few L m T)
    (g : ∀ z∈T,Regular Q W p z) (x : ℕ) (y : ZMod p)
    (a : ∀ z∈T,(z.1:ZMod p)=x) (e : ∀ z∈T,(z.2:ZMod p)=y) :
    T.card≤ Nat.sqrt B := by
  rcases T.eq_empty_or_nonempty with he|⟨t,h⟩
  · simp [he]
  let F : Fin T.card → ℕ × ℕ := fun i => (T.equivFin.symm i).val
  have l (i) : F i∈T := (T.equivFin.symm i).property
  have inj : Function.Injective F := Subtype.val_injective.comp T.equivFin.symm.injective
  let X (i) : ℤ := (F i).1
  let Y (i) : ℤ := (F i).2
  have ax (i) : (X i:ZMod p)=x := by simpa only [X,Int.cast_natCast] using a _ (l i)
  have ay (i) : (Y i:ZMod p)=y := by simpa [Y] using e _ (l i)
  have pat : Patch B p X := by
    refine ⟨r.large,r.fact,b,(x:ℤ),fun i => ?_⟩
    exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp
      (show ((x:ℤ):ZMod p)=X i by rw [ax];simp))
  have der := ((g t h).simple u (a _ h)).2
  rw [e _ h] at der
  have tr : Trace p X Y := SigmaArc.implicit_trace (W:=fun i => W (X i)) Q
    (u.trace p X) (fun i => (W x i:ZMod p)) y (fun i => u.same (a _ (l i))) ay
    (fun i => (g _ (l i)).eq) der
  apply Nat.le_sqrt.mpr
  rw [←sq]
  have pp : p.Prime := Fact.out
  exact (r.test p _ X Y (make_class inj l s f pp.one_lt pat tr)).le

#print axioms ready
#print axioms local_bound
end
end SigmaMoving

/-! Sum the bounds over root residues and then over the input residues at one prime. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

open SigmaLinear (Family Param value slope spec residue Batch Simple Box)
variable {d m n B p h v k L : ℕ}
variable {Q : Family d} {W : ℤ → Fin d → ℤ}
variable {T U : Finset (ℕ × ℕ)}

lemma fixed_input [Fact p.Prime] (r : RangeOK B L v m) (b : B^22≤ p)
    (u : Parameters W) (s : ∀ z∈T,Sizes B v z) (f : Few L m T)
    (g : ∀ z∈T,Regular Q W p z) (x : ℕ) (a : ∀ z∈T,(z.1:ZMod p)=x) :
    T.card≤ Q.natDegree*Nat.sqrt B := by
  let R := (polyAt Q W p x).roots.toFinset
  have c : R.card≤ Q.natDegree := (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans natDegree_map_le)
  refine le_trans (cover_count T R (fun z y => (z.2:ZMod p)=y) (Nat.sqrt B)
    (fun z h => ⟨_,(g _ h).root u (a _ h),rfl⟩) ?_) (Nat.mul_le_mul_right _ c)
  intro y _ S j
  exact local_bound r b u (fun z h => s _ (j h)) (f.subset j)
    (fun z h => g _ (j h)) x y (fun z h => a _ (j h))

lemma fixed_prime [Fact p.Prime] (r : RangeOK B L v m) (b : B^22≤ p)
    (u : Parameters W) (s : ∀ z∈T,Sizes B v z) (f : Few L m T)
    (g : ∀ z∈T,Regular Q W p z) :
    T.card≤ p*(Q.natDegree*Nat.sqrt B) := by
  have c : (univ : Finset (ZMod p)).card=p := by rw [card_univ,ZMod.card]
  refine le_trans (cover_count T univ (fun z y => (z.1:ZMod p)=y)
    (Q.natDegree*Nat.sqrt B) (fun _ _ => ⟨_,mem_univ _,rfl⟩) ?_) (by rw [c])
  intro y _ S j k
  exact fixed_input r b u (fun z h => s _ (j h)) (f.subset j)
    (fun z h => g _ (j h)) y.val (fun z h => by rw [ZMod.natCast_zmod_val];exact k z h)

#print axioms fixed_input
#print axioms fixed_prime
end
end SigmaMoving

/-! Only a bounded number of candidate primes and derivatives are needed. The square root saving absorbs this finite multiplicity. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

open SigmaLinear (Family Param value slope spec residue Batch Simple Box)
variable {d m n B p h v k L : ℕ}
variable {Q : Family d} {W : ℤ → Fin d → ℤ}
variable {T U : Finset (ℕ × ℕ)}

def cost (A : Finset (Family d)) (k : ℕ) := k*A.card*2^k*(A.sup natDegree)

lemma by_primes {A : Finset (Family d)} {S : Finset ℕ} (r : RangeOK B L v m)
    (u : Parameters W) (s : ∀ z∈T,Sizes B v z) (f : Few L m T)
    (b : Batch S (B^22) k)
    (g : ∀ z∈T,∃ p∈S,∃ Q∈A,Regular Q W p z) :
    T.card≤ cost A k*B^22*Nat.sqrt B := by
  let D := (2^k*B^22)*(A.sup natDegree*Nat.sqrt B)
  have eq : (S ×ˢ A).card*D=cost A k*B^22*Nat.sqrt B := by
    rw [card_product,b.1]
    unfold D cost
    ring
  rw [←eq]
  refine cover_count T (S ×ˢ A) (fun z t => Regular t.2 W t.1 z) D ?_ ?_
  · intro z h
    obtain ⟨p,hp,Q,hQ,e⟩ := g _ h
    exact ⟨(p,Q),mem_product.mpr ⟨hp,hQ⟩,e⟩
  rintro ⟨p,Q⟩ h U j g
  obtain ⟨hp,hQ⟩ := mem_product.mp h
  obtain ⟨pr,bp,lp⟩ := b.2 p hp
  let _ : Fact p.Prime := ⟨pr⟩
  exact (fixed_prime (Q:=Q) r bp.le u (fun _ a => s _ (j a)) (f.subset j) g).trans
    (Nat.mul_le_mul lp (Nat.mul_le_mul_right _ (Finset.le_sup hQ)))

lemma absorb (r : 1< B) (s : k^2≤ B) :
    k*B^22*Nat.sqrt B≤ B^23 := by
  have h : k*Nat.sqrt B≤ B := by
    have e : (k*Nat.sqrt B)^2≤ B^2 := by
      rw [mul_pow,sq B]
      exact Nat.mul_le_mul s (show Nat.sqrt B^2≤B by rw [sq];exact Nat.le_sqrt.mp le_rfl)
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by omega) e
  rw [mul_comm k,mul_assoc]
  exact (Nat.mul_le_mul_left _ h).trans_eq (pow_succ B 22).symm

#print axioms by_primes
#print axioms absorb
end
end SigmaMoving

/-! Uniform estimate for moving specializations of an implicit equation. Only the parameter count, polynomial template and height exponent enter the threshold. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

open SigmaLinear (Family Param value slope spec residue Batch Simple Box)
variable {d m n B p h v k L : ℕ}
variable {Q : Family d} {W : ℤ → Fin d → ℤ}
variable {T U : Finset (ℕ × ℕ)}

def Admissible (Q : Family d) (W : ℤ → Fin d → ℤ) (B v h : ℕ)
    (z : ℕ × ℕ) : Prop :=
  Sizes B v z ∧ Box (B^h) (W z.1) ∧ spec Q (W z.1)≠0 ∧ value Q (W z.1) z.2=0

theorem implicit_bound (Q : Family d) (h L : ℕ) (e : Width v m) :
    ∀ᶠ B : ℕ in atTop,∀ W : ℤ → Fin d → ℤ,Parameters W →
    ∀ T : Finset (ℕ × ℕ),(∀ z∈T,Admissible Q W B v h z) →
      Few L m T → T.card≤ B^23 := by
  obtain ⟨A,a⟩ := SigmaLinear.derivatives Q
  obtain ⟨k,t⟩ := SigmaLinear.slope_cost A
  let w := max h 75
  let c := w*k+1
  filter_upwards [ready L e,eventually_ge_atTop (cost A c ^ 2)] with B r g
  have low := r.large
  have bp : 0< B := by omega
  intro W u T s f
  obtain ⟨S,b⟩ := SigmaLinear.batch c (pow_pos bp 22)
  apply le_trans _ (absorb low g)
  refine by_primes r u (fun z j => (s _ j).1) f b ?_
  intro z hz
  obtain ⟨l,g,p,wz⟩ := s z hz
  obtain ⟨P,i,q,j⟩ := a _ _ p wz
  have box : Box (B^w) (W z.1) := by
    intro t
    exact (g t).trans (by exact_mod_cast Nat.pow_le_pow_right bp (le_max_left h 75))
  have ht : |(z.2:ℤ)|≤((B^w:ℕ):ℤ) := by
    simpa using Int.ofNat_le.mpr (l.2.trans
      (Nat.pow_le_pow_right bp (e.high.trans (le_max_right h 75))))
  have h1 : 1< B^w := Nat.one_lt_pow (by unfold w;omega) low
  have size := t i h1 box ht
  rw [←pow_mul] at size
  obtain ⟨p,a',u'⟩ := SigmaArc.select_prime b low j (SigmaArc.size_iff.mpr size)
  exact ⟨p,a',P,i,q,u'⟩

#print axioms implicit_bound
end
end SigmaMoving

/-! Eliminate a nonzero coefficient at a single sample. A relation restricts to a nonzero relation on the remaining columns. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size)
variable {α β : Type} [DecidableEq β] {s : Finset β} {i : β}
variable {B h k : ℕ} {F : α → β → ℤ} {u : β → ℤ}

def Rel (s : Finset β) (F : α → β → ℤ) (u : β → ℤ) : Prop :=
  (∃ j∈s,u j≠0) ∧ ∀ x,∑ j∈s,F x j*u j=0

def cut (F : α → β → ℤ) (a : α) (i : β) (x : α) (j : β) : ℤ :=
  F a i*F x j-F x i*F a j

omit [DecidableEq β] in
lemma cut_sum (a x : α) (i : β) (s : Finset β) (F : α → β → ℤ) (u : β → ℤ) :
    ∑ j∈s,cut F a i x j*u j =
      F a i*(∑ j∈s,F x j*u j) - F x i*(∑ j∈s,F a j*u j) := by
  simp only [cut,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

lemma Rel.cut_down (e : Rel (insert i s) F u) (n : i∉s)
    {a : α} (p : F a i≠0) : Rel s (cut F a i) u := by
  have t (x : α) : F x i*u i+∑ j∈s,F x j*u j=0 := by
    simpa only [sum_insert n] using e.2 x
  constructor
  · by_contra! h
    have b := t a
    rw [sum_eq_zero (fun j hj => by rw [h _ hj,mul_zero]),add_zero] at b
    obtain ⟨j,hj,v⟩ := e.1
    rcases mem_insert.mp hj with rfl|q
    · exact v ((mul_eq_zero.mp b).resolve_left p)
    exact v (h j q)
  intro x
  rw [cut_sum]
  linear_combination F a i*t x-F x i*t a

#print axioms cut_sum
#print axioms Rel.cut_down
end
end SigmaMoving

/-! Restore the eliminated coordinate without introducing any denominators. Its size bound costs just one additional power for the finite sum. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size)
variable {α β : Type} [DecidableEq β] {s : Finset β} {i : β}
variable {B h k : ℕ} {F : α → β → ℤ} {u : β → ℤ}

omit [DecidableEq β] in
lemma size_sum (n : s.card≤ B) (v : ∀ j∈s,Size B h (u j)) : Size B (h+1) (∑ j∈s,u j) := by
  unfold Size
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g:=fun _ => (B:ℤ)^h) v).trans ?_)
  rw [sum_const,nsmul_eq_mul,pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast n) (by positivity)

lemma restore (n : i∉s) {a : α} (p : F a i≠0) (he : Rel s (cut F a i) u)
    (b : 2≤ B) (r : s.card≤ B) (w : ∀ j∈insert i s,Size B h (F a j))
    (t : ∀ j∈s,Size B k (u j)) :
    ∃ v,Rel (insert i s) F v ∧ ∀ j∈insert i s,Size B (h+k+1) (v j) := by
  let v (j : β) := if j=i then -(∑ l∈s,F a l*u l) else F a i*u j
  have e : v i= -(∑ l∈s,F a l*u l) := by simp [v]
  have q (j : β) (l : j∈s) : v j=F a i*u j := by
    have ne : j≠i := fun f => n (f ▸ l)
    simp [v,ne]
  refine ⟨v,⟨?_,?_⟩,?_⟩
  · obtain ⟨j,tj,nj⟩ := he.1
    exact ⟨j,mem_insert_of_mem tj,(q j tj).symm ▸ mul_ne_zero p nj⟩
  · intro x
    have sum : (∑ j∈s,F x j*v j)=F a i*(∑ j∈s,F x j*u j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [q _ hj]
      ring
    rw [sum_insert n,e,sum,←he.2 x,cut_sum]
    ring
  intro j hj
  rcases mem_insert.mp hj with rfl|l
  · rw [e]
    exact (size_sum r (u:=fun z => F a z*u z)
      (fun z g => (w z (mem_insert_of_mem g)).mul (t z g))).neg
  rw [q _ l]
  exact ((w i (mem_insert_self _ _)).mul (t j l)).weaken b (Nat.le_succ _)

#print axioms size_sum
#print axioms restore
end
end SigmaMoving

/-! The number of sample rows is arbitrary. A small integral dependence exists as soon as any integral dependence exists. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

open SigmaGraph (Size)
variable {α β : Type} [DecidableEq β] {s : Finset β} {i : β}
variable {B h k : ℕ} {F : α → β → ℤ} {u : β → ℤ}

def height : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1,h => h+height n (h+h+1)+1

lemma short (b : 2≤ B) (r : s.card≤ B) (t : ∀ x,∀ j∈s,Size B h (F x j))
    (e : Rel s F u) :
    ∃ v,Rel s F v ∧ ∀ j∈s,Size B (height s.card h) (v j) := by
  induction s using Finset.induction_on generalizing F h with
  | empty => obtain ⟨_,a,_⟩ := e.1;simp at a
  | @insert i s n ih =>
    rw [card_insert_of_notMem n,height]
    rw [card_insert_of_notMem n] at r
    by_cases z : ∃ a,F a i≠0
    · obtain ⟨a,p⟩ := z
      have ht (x : α) (j : β) (q : j∈s) : Size B (h+h+1) (cut F a i x j) := by
        have ai := t a i (mem_insert_self _ _)
        have xi := t x i (mem_insert_self _ _)
        simpa only [max_self,cut] using
          (ai.mul (t x j (mem_insert_of_mem q))).sub (xi.mul (t a j (mem_insert_of_mem q))) b
      obtain ⟨v,j,k⟩ := ih (by omega) ht (e.cut_down n p)
      exact restore n p j b (by omega) (t a) k
    push Not at z
    let v (j : β) : ℤ := if j=i then 1 else 0
    refine ⟨v,⟨⟨i,mem_insert_self _ _,by simp [v]⟩,?_⟩,?_⟩
    · intro x
      simp [v,z x]
    intro j _
    have q : Size B 0 (v j) := by unfold v;split <;> simp [Size]
    exact q.weaken b (Nat.zero_le _)

#print axioms short
end
end SigmaMoving

/-! Use an ordinary polynomial in the input for each coefficient of the equation in the output. The same finite sum works over all rings used below. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

open SigmaLinear (Family Param value slope spec residue Batch Simple Box)
variable {d m n B p h v k L : ℕ}
variable {Q : Family d} {W : ℤ → Fin d → ℤ}
variable {T U : Finset (ℕ × ℕ)}
open SigmaGraph (Size)
variable {a : Fin n × Fin n → ℤ} {z : ℕ × ℕ}

def series {R : Type} [CommRing R] (w : Fin n → R) : R[X] :=
  ∑ i,C (w i)*X^i.val

lemma series_coeff {R : Type} [CommRing R] (w : Fin n → R) (j : Fin n) :
    (series w).coeff j.val=w j := by
  simp only [series,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj]
  simp

lemma series_deg {R : Type} [CommRing R] [Nontrivial R] (w : Fin n → R) : (series w).natDegree≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans i.isLt.le)

lemma series_at {R : Type} [CommRing R] (w : Fin n → R) (x : R) :
    (series w).eval x=∑ i,w i*x^i.val := by
  simp [series,eval_finsetSum]

lemma series_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : Fin n → R) :
    (series w).map f=series (fun i => f (w i)) := by
  simp [series,Polynomial.map_sum]

def monoValue (z : ℕ × ℕ) (i : Fin n × Fin n) : ℤ :=
  (z.1:ℤ)^i.1.val*(z.2:ℤ)^i.2.val

def col (a : Fin n × Fin n → ℤ) (j : Fin n) : ℤ[X] :=
  series (fun i => a (i,j))

def params (a : Fin n × Fin n → ℤ) (x : ℤ) (j : Fin n) : ℤ :=
  (col a j).eval x

lemma parameters (a : Fin n × Fin n → ℤ) : Parameters (params a) :=
  fun j => ⟨col a j,fun _ => rfl⟩

def family (n : ℕ) : Family n := series (fun j => MvPolynomial.X j)

lemma specialization (w : Fin n → ℤ) :
    spec (family n) w=series w := by
  rw [spec,family,series_map]
  simp

lemma value_eq (a : Fin n × Fin n → ℤ) (z : ℕ × ℕ) :
    value (family n) (params a z.1) z.2 = ∑ i,monoValue z i*a i := by
  rw [value,specialization,series_at,Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [params,col,series_at,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold monoValue
  ring

#print axioms series_coeff
#print axioms series_deg
#print axioms series_at
#print axioms series_map
#print axioms parameters
#print axioms specialization
#print axioms value_eq
end
end SigmaMoving

/-! Any low-degree integral equation on the samples can be replaced by one of bounded height on every sample. No control on the original coefficients is required. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

open SigmaLinear (Family Param value slope spec residue Batch Simple Box)
variable {d m n B p h v k L : ℕ}
variable {Q : Family d} {W : ℤ → Fin d → ℤ}
variable {T U : Finset (ℕ × ℕ)}
open SigmaGraph (Size)
variable {a : Fin n × Fin n → ℤ} {z : ℕ × ℕ}

def OnCurve (n : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  ∃ a : Fin n × Fin n → ℤ,a≠0 ∧ ∀ z∈T,value (family n) (params a z.1) z.2=0

def budget (n : ℕ) := height (n*n) (42*n+75*n)

lemma size_mono (b : 2≤ B) (s : Sizes B v z) (u : v≤75)
    (j : Fin n × Fin n) : Size B (42*n+75*n) (monoValue z j) := by
  have t : Size B 42 z.1 := by simpa [Size] using Int.ofNat_le.mpr s.1
  have w : Size B v z.2 := by simpa [Size] using Int.ofNat_le.mpr s.2
  exact ((t.power j.1.val).mul ((w.weaken b u).power j.2.val)).weaken b
    (Nat.add_le_add (Nat.mul_le_mul_left _ j.1.isLt.le) (Nat.mul_le_mul_left _ j.2.isLt.le))

lemma small_form (b : 2≤ B) (p : n*n≤ B)
    (s : ∀ z∈T,Sizes B v z) (u : v≤75) (f : OnCurve n T) :
    ∃ a : Fin n × Fin n → ℤ,a≠0 ∧ (∀ i,Size B (budget n) (a i)) ∧
      ∀ z∈T,value (family n) (params a z.1) z.2=0 := by
  obtain ⟨a,l,k⟩ := f
  let F (z : T) (j : Fin n × Fin n) := monoValue z.val j
  have g : Rel univ F a := by
    constructor
    · obtain ⟨j,h⟩ := Function.ne_iff.mp l
      exact ⟨_,mem_univ _,h⟩
    intro w
    exact (value_eq a w.val).symm.trans (k _ w.property)
  have r : (univ : Finset (Fin n × Fin n)).card=n*n := by simp
  obtain ⟨c,⟨⟨j,_,e⟩,d⟩,t⟩ := short b (r.le.trans p)
    (fun z i _ => size_mono b (s _ z.property) u i) g
  rw [r] at t
  refine ⟨c,fun m => e (congrFun m j),fun i => t i (mem_univ _),?_⟩
  exact fun z h => (value_eq c z).trans (d ⟨z,h⟩)

lemma small_params (b : 2≤ B) (p : n≤ B)
    (s : Sizes B v z) (u : ∀ i,Size B (budget n) (a i)) :
    Box (B^(budget n+42*n+1)) (params a z.1) := by
  intro j
  rw [params,col,series_at,Nat.cast_pow]
  refine size_sum (show (univ : Finset (Fin n)).card≤ B by simpa using p) ?_
  intro i _
  have q : Size B 42 z.1 := by simpa [Size] using Int.ofNat_le.mpr s.1
  exact (u (i,j)).mul ((q.power _).weaken b (Nat.mul_le_mul_left _ i.isLt.le))

#print axioms size_mono
#print axioms small_form
#print axioms small_params
end
end SigmaMoving

/-! At most n inputs can turn all the coefficient polynomials into zero. Those inputs account for the vertical lines. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

open SigmaLinear (Family Param value slope spec residue Batch Simple Box)
variable {d m n B p h v k L : ℕ}
variable {Q : Family d} {W : ℤ → Fin d → ℤ}
variable {T U : Finset (ℕ × ℕ)}
open SigmaGraph (Size)
variable {a : Fin n × Fin n → ℤ} {z : ℕ × ℕ}

lemma nonzero_column (u : a≠0) : ∃ j,col a j≠0 := by
  obtain ⟨⟨i,j⟩,g⟩ := Function.ne_iff.mp u
  refine ⟨j,fun f => g ?_⟩
  have e := series_coeff (fun k => a (k,j)) i
  rw [←show series (fun k => a (k,j))=col a j from rfl] at f
  rw [f,coeff_zero] at e
  exact e.symm

lemma vertical (u : a≠0) (T : Finset (ℕ × ℕ)) :
    ∃ V : Finset ℕ,V.card≤ n ∧
      ∀ z∈T,z.1∉V → spec (family n) (params a z.1)≠0 := by
  obtain ⟨j,k⟩ := nonzero_column u
  let V : Finset ℕ := (T.image Prod.fst).filter (fun x : ℕ => (col a j).eval (x:ℤ)=0)
  refine ⟨V,?_,?_⟩
  · have r : V.card≤(col a j).roots.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun x : ℕ => (x:ℤ))
      · exact fun x h => Multiset.mem_toFinset.mpr ((mem_roots k).mpr (mem_filter.mp h).2)
      exact (Nat.cast_injective (R:=ℤ)).injOn
    exact r.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (series_deg (fun i => a (i,j)))))
  intro z hz s l
  rw [specialization] at l
  have e := series_coeff (params a z.1) j
  rw [l,coeff_zero] at e
  exact s (mem_filter.mpr ⟨mem_image_of_mem _ hz,e.symm⟩)

def form (a : Fin n × Fin n → ℤ) : Polynomial (ℚ[X]) :=
  series (fun j => (col a j).map (Int.castRingHom ℚ))

lemma form_ne (u : a≠0) : form a≠0 := by
  obtain ⟨j,k⟩ := nonzero_column u
  intro h
  have e := series_coeff (fun i => (col a i).map (Int.castRingHom ℚ)) j
  change (form a).coeff j.val=_ at e
  rw [h,coeff_zero] at e
  apply k
  have f : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  apply Polynomial.map_injective _ f
  simpa only [Polynomial.map_zero] using e.symm

#print axioms nonzero_column
#print axioms vertical
#print axioms form_ne
end
end SigmaMoving

/-! Substitution of a graph of degree below m in the bivariate equation gives a univariate polynomial of degree at most n + mn. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

open SigmaLinear (Family Param value slope spec residue Batch Simple Box)
variable {d m n B p h v k L : ℕ}
variable {Q : Family d} {W : ℤ → Fin d → ℤ}
variable {T U : Finset (ℕ × ℕ)}
open SigmaGraph (Size)
variable {a : Fin n × Fin n → ℤ} {z : ℕ × ℕ}

variable {P : ℚ[X]}

lemma along_degree (a : Fin n × Fin n → ℤ) (p : P.natDegree< m) :
    ((form a).eval P).natDegree≤ n+m*n := by
  rw [form,series_at]
  apply natDegree_sum_le_of_forall_le
  intro j _
  refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_map_le.trans (series_deg _)) ?_)
  rw [natDegree_pow,mul_comm]
  exact Nat.mul_le_mul p.le j.isLt.le

lemma along_value (a : Fin n × Fin n → ℤ) (b : Matches P z)
    (u : value (family n) (params a z.1) z.2=0) :
    ((form a).eval P).eval (z.1:ℚ)=0 := by
  rw [form,series_at,eval_finsetSum]
  have h (j : Fin n) : ((col a j).map (Int.castRingHom ℚ)).eval (z.1:ℚ)=
      (params a z.1 j:ℚ) := by
    simp [params]
  rw [value,specialization,series_at] at u
  unfold Matches at b
  simp only [eval_mul,eval_pow,h,b]
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_zero]
    using congrArg (Int.cast (R:=ℚ)) u

def branches (a : Fin n × Fin n → ℤ) (m : ℕ) : Finset ℚ[X] :=
  (form a).roots.toFinset.filter (fun P => P.natDegree< m)

lemma branch_count (a : Fin n × Fin n → ℤ) (m : ℕ) : (branches a m).card≤ n :=
  (card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (series_deg _)))

lemma branch_low (b : P∈branches a m) : P.natDegree< m :=
  (mem_filter.mp b).2

#print axioms along_degree
#print axioms along_value
#print axioms branch_count
#print axioms branch_low
end
end SigmaMoving

/-! Outside the polynomial components, no graph of low degree can contain more sample points than the degree of the substituted equation. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

open SigmaLinear (Family Param value slope spec residue Batch Simple Box)
variable {d m n B p h v k L : ℕ}
variable {Q : Family d} {W : ℤ → Fin d → ℤ}
variable {T U : Finset (ℕ × ℕ)}
open SigmaGraph (Size)
variable {a : Fin n × Fin n → ℤ} {z : ℕ × ℕ}

lemma few (u : a≠0) (q : ∀ z∈T,value (family n) (params a z.1) z.2=0)
    (v : ∀ z∈T,∀ P∈branches a m,¬Matches P z) :
    Few (n+m*n) m T := by
  intro P h S s e
  by_cases w : (form a).eval P=0
  · have k : P∈branches a m := mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots (form_ne u)).mpr w),h⟩
    have z : S=∅ := eq_empty_iff_forall_notMem.mpr
      (fun x p => v x (s p) P k (e x p))
    simp [z]
  have c : S.card≤((form a).eval P).roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => (x.1:ℚ))
    · exact fun z l => Multiset.mem_toFinset.mpr ((mem_roots w).mpr
        (along_value a (e z l) (q _ (s l))))
    intro x f y g hl
    have i := e _ f
    have j := e _ g
    unfold Matches at i j
    change (x.1:ℚ)=y.1 at hl
    rw [hl,j] at i
    exact Prod.ext (Nat.cast_injective hl) (Nat.cast_injective i.symm)
  exact c.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (along_degree _ h)))

def Covered (V : Finset ℕ) (F : Finset ℚ[X]) (z : ℕ × ℕ) :=
  z.1∈V ∨ ∃ P∈F,Matches P z

def Cover (n m B : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  ∃ V : Finset ℕ,∃ F : Finset ℚ[X],∃ S : Finset (ℕ × ℕ),
    V.card≤ n ∧ F.card≤ n ∧ (∀ P∈F,P.natDegree< m) ∧
    S.card≤ B^23 ∧ ∀ z∈T,Covered V F z ∨ z∈S

#print axioms few
end
end SigmaMoving

/-! A single moving equation cuts out only a few vertical lines and a few polynomial graphs, up to a uniform exceptional set. All coefficients may depend on the box. -/

namespace SigmaMoving
noncomputable section
open Filter Finset Polynomial
open SigmaArc
open scoped Classical BigOperators IntermediateField

open SigmaLinear (Family Param value slope spec residue Batch Simple Box)
variable {d m n B p h v k L : ℕ}
variable {Q : Family d} {W : ℤ → Fin d → ℤ}
variable {T U : Finset (ℕ × ℕ)}
open SigmaGraph (Size)
variable {a : Fin n × Fin n → ℤ} {z : ℕ × ℕ}

theorem curve (n : ℕ) (e : Width v m) :
    ∀ᶠ B : ℕ in atTop,∀ T : Finset (ℕ × ℕ),
      (∀ z∈T,Sizes B v z) → OnCurve n T → Cover n m B T := by
  filter_upwards [implicit_bound (family n) (budget n+42*n+1) (n+m*n) e,
    eventually_ge_atTop 2,eventually_ge_atTop n,eventually_ge_atTop (n*n)] with B w b c l
  intro T h p
  obtain ⟨a,u,t,q⟩ := small_form b l h e.high p
  obtain ⟨V,g,r⟩ := vertical u T
  let S := T.filter (fun z => ¬Covered V (branches a m) z)
  have s : S⊆T := filter_subset _ _
  have lost (z) (j : z∈S) : ¬Covered V (branches a m) z := (mem_filter.mp j).2
  refine ⟨V,branches a m,S,g,branch_count a m,fun _ h' => branch_low h',?_,?_⟩
  · apply w (params a) (parameters a) S
    · intro z j
      have x := s j
      exact ⟨h _ x,small_params b c (h _ x) t,
        r _ x (fun y => lost z j (.inl y)),q _ x⟩
    exact few u (fun z j => q _ (s j))
      (fun z j P y f => lost z j (.inr ⟨P,y,f⟩))
  intro z j
  exact or_iff_not_imp_left.mpr (fun k => mem_filter.mpr ⟨j,k⟩)

theorem lines (n : ℕ) :
    ∀ᶠ B : ℕ in atTop,∀ T : Finset (ℕ × ℕ),
      (∀ z∈T,Sizes B 42 z) → OnCurve n T → Cover n 2 B T :=
  curve n narrow

theorem parabolas (n : ℕ) :
    ∀ᶠ B : ℕ in atTop,∀ T : Finset (ℕ × ℕ),
      (∀ z∈T,Sizes B 50 z) → OnCurve n T → Cover n 3 B T :=
  curve n medium

theorem cubics (n : ℕ) :
    ∀ᶠ B : ℕ in atTop,∀ T : Finset (ℕ × ℕ),
      (∀ z∈T,Sizes B 75 z) → OnCurve n T → Cover n 4 B T :=
  curve n wide

#print axioms curve
#print axioms lines
#print axioms parabolas
#print axioms cubics
end
end SigmaMoving
