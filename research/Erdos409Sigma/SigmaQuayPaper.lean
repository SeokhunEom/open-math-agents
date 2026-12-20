import SigmaRungPaper
import SigmaHelmPaper

/-! Long paths under a finite number of affine predictions of the next base give a recurrent algebraic path. -/

/-! A menu of affine predictions of the next base gives a single plane curve at all interior times. -/

namespace SigmaQuay
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaSieve (Chain)
open SigmaAtlas (ZeroAt Bidegree)
open SigmaRung (plan localize step)
open SigmaPinned (part)
variable {M L j i d : ℕ} {a q : ℕ → ℕ} {m b : Fin j → ℚ}

def Line (m b : ℚ) : Fin 2 × Fin 2 → ℚ :=
  fun z => if z.2=0 then if z.1=0 then b else m else if z.1=0 then -1 else 0

lemma accepted {s t : ℕ} {u v : ℚ} (e : (t:ℚ)=u*s+v) : step (Line u v) s t := by
  unfold step SigmaRung.valid
  rw [SigmaRung.criterion]
  refine ⟨?_,1,?_⟩
  · simp [SigmaRung.slot,Fin.sum_univ_two,Line]
    linarith
  · simp [SigmaRung.slot,Line]

def Follows (L : ℕ) (q : ℕ → ℕ) (m b : Fin j → ℚ) :=
  ∀ i< L,∃ t,(q (i+1):ℚ)=m t*q i+b t

theorem together (j : ℕ) : ∃ d : ℕ,∀ᶠ M : ℕ in atTop,∀ m b : Fin j → ℚ,
    ∃ Y : Polynomial (ℤ[X]),Bidegree d Y ∧
      ∀ L a q,Chain M L a q → Follows L q m b → ∀ i,i+3≤ L → ZeroAt Y (q i) (a i) := by
  obtain ⟨n,h⟩ := SigmaRung.curve 2
  refine ⟨Fintype.card (Fin 3 → Fin j)*n+1,?_⟩
  filter_upwards [h] with M v
  intro m b
  let P := fun t => Line (m t) (b t)
  choose Y y z using fun t => v (plan (d:=1) P t)
  obtain ⟨u,r⟩ := SigmaRung.combine Y univ y
  rw [card_univ] at u
  refine ⟨_,u,?_⟩
  intro L a q g s i h
  have k : SigmaRung.windows (plan (d:=1) P) q i 1 := by
    apply localize
    intro f e _
    obtain ⟨t,w⟩ := s f (by omega)
    exact ⟨t,accepted w⟩
  obtain ⟨t,w⟩ := k 0 (by decide)
  refine r _ _ ⟨t,mem_univ _,?_⟩
  rw [add_zero] at w
  simpa only [part,add_zero] using z t _ _ (SigmaRung.cut g h) w

#print axioms accepted
#print axioms together
end
end SigmaQuay

/-! All invariant rational sequences form an ordered coefficient field. -/

namespace SigmaQuay
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaReed (R)
open SigmaTone (seq ofNat)
open SigmaHelm (Fixed)
open SigmaChord (Returns view)
variable {v : Ultrafilter ℕ} {τ N a q : ℕ → ℕ} {d i j k : ℕ}

def fieldOf (v : Ultrafilter ℕ) (τ : ℕ → ℕ) : Subfield (R v) where
  carrier := {x | ∃ F : ℕ → ℚ, Fixed τ F ∧ (F:R v)=x}
  zero_mem' := ⟨0,fun _ => rfl,rfl⟩
  one_mem' := ⟨1,fun _ => rfl,rfl⟩
  add_mem' := by
    rintro _ _ ⟨F,h,rfl⟩ ⟨G,j,rfl⟩
    exact ⟨F+G,fun n => by simp [h n,j n],Germ.coe_add _ _⟩
  mul_mem' := by
    rintro _ _ ⟨F,h,rfl⟩ ⟨G,j,rfl⟩
    exact ⟨F*G,fun n => by simp [h n,j n],Germ.coe_mul _ _⟩
  neg_mem' := by
    rintro _ ⟨F,h,rfl⟩
    exact ⟨-F,fun n => by simp [h n],Germ.coe_neg _⟩
  inv_mem' := by
    rintro _ ⟨F,h,rfl⟩
    exact ⟨F⁻¹,fun n => by simp [h n],Germ.coe_inv _⟩

local notation "D" => fieldOf v τ

def keep (v : Ultrafilter ℕ) (x : ℕ → ℚ) (h : Fixed τ x) : fieldOf v τ :=
  ⟨(x:R v),x,h,rfl⟩

lemma specialize (p : D[X]) :
    ∃ E : ℕ → ℚ → ℚ,(∀ n,E (τ n)=E n) ∧
      ∀ t : ℕ → ℚ,((fun n => E n (t n)):R v)=aeval (t:R v) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨E,s,h⟩ := hp
    obtain ⟨G,u,j⟩ := hq
    refine ⟨fun n x => E n x+G n x,fun n => by simp only [s,u],fun t => ?_⟩
    rw [map_add,←h,←j]
    rfl
  | monomial i a =>
    obtain ⟨F,g,h⟩ := a.property
    refine ⟨fun n x => F n*x^i,fun n => by simp only [g n],fun t => ?_⟩
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
    change _=(a:R v)*(t:R v)^i
    rw [←h,←Germ.coe_pow,←Germ.coe_mul]
    rfl

#print axioms specialize
end
end SigmaQuay

/-! The box and the two consecutive links determine the earlier cofactor from three bases. -/

namespace SigmaQuay
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaReed (R)
open SigmaTone (seq ofNat)
open SigmaHelm (Fixed)
open SigmaChord (Returns view)
variable {v : Ultrafilter ℕ} {τ N a q : ℕ → ℕ} {d i j k : ℕ}
local notation "D" => fieldOf v τ
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)

structure Sample (v : Ultrafilter ℕ) (N τ a q : ℕ → ℕ) : Prop
    extends SigmaChord.Chain v N τ a q 5 where
  back : Returns v τ
  box : ∀ i,∀ᶠ n in v,view τ a n i*view τ q n i^2≤ N n^5

lemma eq_at {x y : ℕ → ℕ} :
    ofNat v x=ofNat v y ↔ ∀ᶠ n in v,x n=y n := by
  rw [ofNat,ofNat,Germ.coe_eq]
  simp only [EventuallyEq,Nat.cast_inj]

theorem triple (c : Sample v N τ a q) :
    Function.Injective fun i => (Q i,Q (i+1),Q (i+2)) := by
  intro i k e
  obtain ⟨x,y,z⟩ := (show Q i=Q k ∧ Q (i+1)=Q (k+1) ∧ Q (i+2)=Q (k+2) by
    simpa only [Prod.mk.injEq] using e)
  have w : A i=A k := by
    apply eq_at.mpr
    filter_upwards [eq_at.mp x,eq_at.mp y,eq_at.mp z,c.right i,c.right (i+1),c.right (i+2),
      c.rem (i+1),c.rem (i+2),c.box i,c.box k,c.step i,c.step (i+1),c.step k,c.step (k+1)]
      with n p s t u v l f g h d r m b j
    unfold SigmaTone.Pair at b j
    rw [←p] at d
    rw [←p,←s] at b
    rw [←s,←t] at j
    exact SigmaShape.recover_unique u.2.1 v.2.1 l.2.1 v.1 f l.1 g h d r m b j
  apply (SigmaHelm.rises c.toChain).injective
  exact congrArg₂ (fun a q => a*q^2) w x

#print axioms eq_at
#print axioms triple
end
end SigmaQuay

/-! A prediction from a finite menu prevents any base from being algebraic over the invariant field. -/

namespace SigmaQuay
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaReed (R)
open SigmaTone (seq ofNat)
open SigmaHelm (Fixed)
open SigmaChord (Returns view)
variable {v : Ultrafilter ℕ} {τ N a q : ℕ → ℕ} {d i j k : ℕ}
local notation "D" => fieldOf v τ
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)

def Menu {K : Type} [Field K] (B : Subfield K) (q : ℕ → K) (m b : Fin j → B) :=
  ∀ i,∃ t,q (i+1)=(m t:K)*q i+(b t:K)

lemma finite_hits {K : Type} [Field K] {B : Subfield K} {x : ℕ → K} {m b : Fin j → B}
    (c : Menu B x m b) (g : Function.Injective fun i => (x i,x (i+1),x (i+2)))
    {S : Set K} (h : S.Finite) : {i | x i∈S}.Finite := by
  let f := fun z : K × Fin j => (m z.2:K)*z.1+(b z.2:K)
  let U := f '' (S ×ˢ Set.univ)
  have u : U.Finite := (h.prod (Set.finite_univ (α:=Fin j))).image f
  have t := (u.prod (Set.finite_univ (α:=Fin j))).image f
  apply ((h.prod (u.prod t)).preimage g.injOn).subset
  intro i p
  obtain ⟨y,k⟩ := c i
  obtain ⟨w,l⟩ := c (i+1)
  have a : x (i+1)∈U := ⟨(x i,y),⟨p,Set.mem_univ _⟩,k.symm⟩
  exact ⟨p,a,(x (i+1),w),⟨a,Set.mem_univ _⟩,l.symm⟩

theorem moving {m b : Fin j → D} (c : Sample v N τ a q) (h : Menu D Q m b) (i : ℕ) :
    Transcendental D (Q i) := by
  let x := fun (i n : ℕ) => (view τ q n i:ℚ)
  have s (i m n) : x i (τ^[m] n)=x (i+m) n := by simp only [x,SigmaChord.add_view]
  change Transcendental D (x i:R v)
  rintro ⟨p,y,b⟩
  obtain ⟨E,f,z⟩ := specialize p
  rw [←z,←Germ.coe_zero,Germ.coe_eq] at b
  have a : {m : ℕ | aeval (x m:R v) p=0}.Finite :=
    finite_hits h (triple c) (SigmaCanto.finite_zeros y)
  obtain ⟨M,k⟩ := a.bddAbove
  obtain ⟨l,t,r⟩ := SigmaPipe.far c.back (fun n => E n (x i n)=0) b M
  have e (n) : E (τ^[l] n)=E n := by
    clear t r
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply',f,ih]
  have c : i+l≤ M := by
    apply k
    change aeval (x (i+l):R v) p=0
    rw [←z,←Germ.coe_zero,Germ.coe_eq]
    exact r.mono fun n h => by simpa only [e,s,Pi.zero_apply] using h
  omega

#print axioms finite_hits
#print axioms moving
end
end SigmaQuay

/-! Treat each transcendental base as an indeterminate via the corresponding field embedding. -/

namespace SigmaQuay
noncomputable section
open Polynomial
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K] {x y : K}

def send (e : Transcendental F x) : RatFunc F →+* K :=
  IsFractionRing.lift (g:=(aeval (R:=F) x).toRingHom) (transcendental_iff_injective.mp e)

lemma send_poly (e : Transcendental F x) (p : F[X]) :
    send e (algebraMap F[X] (RatFunc F) p)=aeval x p :=
  IsFractionRing.lift_algebraMap (g:=(aeval (R:=F) x).toRingHom)
    (transcendental_iff_injective.mp e) p

lemma send_X (e : Transcendental F x) : send e RatFunc.X=x := by
  rw [←RatFunc.algebraMap_X,send_poly,aeval_X]

lemma send_C (e : Transcendental F x) (u : F) :
    send e (RatFunc.C u)=algebraMap F K u := by
  rw [←RatFunc.algebraMap_C,send_poly,aeval_C]

def Holds (e : Transcendental F x) (a : K) (P : Polynomial (RatFunc F)) :=
  P.eval₂ (send e) a=0

lemma convert (e : Transcendental F x) (a : K) (P : Polynomial F[X]) :
    Holds e a (P.map (algebraMap F[X] (RatFunc F))) ↔
    P.eval₂ (aeval x).toRingHom a=0 := by
  have h : (send e).comp (algebraMap F[X] (RatFunc F))=(aeval x).toRingHom :=
    RingHom.ext (send_poly e)
  rw [Holds,eval₂_map,h]

#print axioms send_poly
#print axioms send_X
#print axioms send_C
#print axioms convert
end
end SigmaQuay

/-! Read the equation through its bounded rectangular array of integer coefficients. -/

namespace SigmaQuay
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaReed (R)
open SigmaTone (seq ofNat)
open SigmaHelm (Fixed)
open SigmaChord (Returns view)
variable {v : Ultrafilter ℕ} {τ N a q : ℕ → ℕ} {d i j k : ℕ}
open SigmaMoving (series series_coeff series_at)
open SigmaAtlas (ZeroAt Bidegree coeffs)

def plane {B : Type} [CommRing B] (c : Fin d × Fin d → B) :=
  series (fun j => series (fun i => c (i,j)))

lemma plane_ne {B : Type} [CommRing B] {c : Fin d × Fin d → B} (e : c≠0) : plane c≠0 := by
  intro h
  apply e
  funext ⟨i,j⟩
  have w := congrArg (fun p : Polynomial (B[X]) => (p.coeff j.val).coeff i.val) h
  simpa only [plane,series_coeff,coeff_zero,Pi.zero_apply] using w

lemma plane_value {B K : Type} [Field B] [Field K] [Algebra B K]
    (c : Fin d × Fin d → B) (x y : K) :
    (plane c).eval₂ (aeval x).toRingHom y=
    ∑ j, (∑ i,algebraMap B K (c (i,j))*x^i.val)*y^j.val := by
  simp only [plane,series,eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,
    AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_sum,map_mul,aeval_C,map_pow,aeval_X]

lemma numeric {Y : Polynomial (ℤ[X])} {s t : ℕ} (h : Bidegree d Y) (e : ZeroAt Y s t) :
    ∑ j : Fin d, (∑ i : Fin d,(coeffs d Y (i,j):ℚ)*(s:ℚ)^i.val)*(t:ℚ)^j.val=0 := by
  unfold ZeroAt at e
  rw [←h.expand,evalEval,series_at,eval_finsetSum] at e
  simp only [eval_mul,eval_pow,eval_C,SigmaMoving.col,series_at] at e
  exact_mod_cast e

#print axioms plane_ne
#print axioms plane_value
#print axioms numeric
end
end SigmaQuay

/-! Pass the invariant coefficients and their simultaneous vanishing to the ordered field. -/

namespace SigmaQuay
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaReed (R)
open SigmaTone (seq ofNat)
open SigmaHelm (Fixed)
open SigmaChord (Returns view)
variable {v : Ultrafilter ℕ} {τ N a q : ℕ → ℕ} {d i j k : ℕ}
local notation "D" => fieldOf v τ
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)
open SigmaAtlas (ZeroAt Bidegree coeffs)
variable {Y : ℕ → Polynomial (ℤ[X])}

def gather (v : Ultrafilter ℕ) (d : ℕ) (h : ∀ n,Y (τ n)=Y n) :
    Fin d × Fin d → fieldOf v τ :=
  fun z => keep v (fun n => (coeffs d (Y n) z:ℚ)) (fun n => by simp only [h n])

lemma gather_ne (h : ∀ n,Y (τ n)=Y n) (w : ∀ᶠ n in v,Bidegree d (Y n)) :
    gather v d h ≠ 0 := by
  have z : ∀ᶠ n in v,∃ i,coeffs d (Y n) i ≠ 0 := by
    filter_upwards [w] with n t
    by_contra! b
    exact t.nonzero (funext b)
  obtain ⟨i,p⟩ := Ultrafilter.eventually_exists_iff.mp z
  intro a
  have t : ((fun n => (coeffs d (Y n) i:ℚ)):R v)=0 :=
    congrArg Subtype.val (congrFun a i)
  rw [←Germ.coe_zero,Germ.coe_eq] at t
  obtain ⟨n,b,s⟩ := (p.and t).exists
  exact b (by exact_mod_cast (show (coeffs d (Y n) i:ℚ)=0 from s))

lemma gather_value {x y : ℕ → ℕ} (h : ∀ n,Y (τ n)=Y n)
    (w : ∀ᶠ n in v,Bidegree d (Y n)) (l : ∀ᶠ n in v,ZeroAt (Y n) (x n) (y n)) :
    (plane (gather v d h)).eval₂ (aeval (ofNat v x)).toRingHom (ofNat v y)=0 := by
  let f := fun z : Fin d × Fin d => fun n => (coeffs d (Y n) z:ℚ)
  let r := fun n => (x n:ℚ)
  let s := fun n => (y n:ℚ)
  have p : (↑(∑ j : Fin d, (∑ i : Fin d,f (i,j)*r^i.val)*s^j.val : ℕ → ℚ) : R v)=0 := by
    rw [←Germ.coe_zero,Germ.coe_eq]
    filter_upwards [w,l] with n u t
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,Pi.zero_apply]
    exact numeric u t
  simp only [Germ.coe_sum,Germ.coe_mul,Germ.coe_pow] at p
  rw [plane_value]
  exact p

#print axioms gather_ne
#print axioms gather_value
end
end SigmaQuay

/-! An invariant equation for the sampled integral pairs provides a common polynomial over the rational function field. -/

namespace SigmaQuay
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaReed (R)
open SigmaTone (seq ofNat)
open SigmaHelm (Fixed)
open SigmaChord (Returns view)
variable {v : Ultrafilter ℕ} {τ N a q : ℕ → ℕ} {d i j k : ℕ}
local notation "D" => fieldOf v τ
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)
open SigmaAtlas (ZeroAt Bidegree coeffs)
variable {Y : ℕ → Polynomial (ℤ[X])}

structure Data (v : Ultrafilter ℕ) (N τ a q : ℕ → ℕ) : Prop extends Sample v N τ a q where
  lines : ∃ (j : ℕ) (m b : Fin j → fieldOf v τ),Menu (fieldOf v τ) (seq v (view τ q)) m b
  trans : ∀ i,Transcendental (fieldOf v τ) (seq v (view τ q) i)
  law : ∃ P : Polynomial (RatFunc (fieldOf v τ)),P≠0 ∧
    ∀ i,Holds (trans i) (seq v (view τ a) i) P

lemma data (s : Sample v N τ a q) {m b : Fin j → D}
    (g : Menu D Q m b) (h : ∀ n,Y (τ n)=Y n)
    (w : ∀ᶠ n in v,Bidegree d (Y n))
    (z : ∀ i,∀ᶠ n in v,ZeroAt (Y n) (view τ q n i) (view τ a n i)) :
    Data v N τ a q := by
  refine ⟨s,⟨j,m,b,g⟩,moving s g,?_⟩
  let f := algebraMap D[X] (RatFunc D)
  refine ⟨(plane (gather v d h)).map f,?_,fun i => (convert _ _ _).mpr (gather_value h w (z i))⟩
  intro e
  apply plane_ne (gather_ne h w)
  apply Polynomial.map_injective f (IsFractionRing.injective _ _)
  rw [e,Polynomial.map_zero]

lemma menu_of {m b : Fin j → ℕ → ℚ} (u : ∀ t,Fixed τ (m t)) (r : ∀ t,Fixed τ (b t))
    (h : ∀ i,∀ᶠ n in v,∃ t,(view τ q n (i+1):ℚ)=m t n*view τ q n i+b t n) :
    Menu D Q (fun t => keep v (m t) (u t)) (fun t => keep v (b t) (r t)) := by
  intro i
  obtain ⟨t,z⟩ := Ultrafilter.eventually_exists_iff.mp (h i)
  refine ⟨t,?_⟩
  change ofNat v _=(m t:R v)*ofNat v _+(b t:R v)
  rw [ofNat,ofNat,←Germ.coe_mul,←Germ.coe_add,Germ.coe_eq]
  exact z

#print axioms data
#print axioms menu_of
end
end SigmaQuay

/-! Longer and longer segments with the same menu size give recurrent points satisfying the common equation. -/

namespace SigmaQuay
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTone (PrimeBox)
open SigmaChord (pos level advance sample read_sample shift)
open SigmaSieve (Chain)
variable {M L j : ℕ} {a q : ℕ → ℕ}

lemma boxes (r : Chain M L a q) : PrimeBox 5 M L a ∧ PrimeBox 5 M L q := by
  constructor
  · intro i l
    obtain ⟨h,p,_,_,_,y,_,g⟩ := r.1 i l
    exact ⟨h,y,(Nat.le_mul_of_pos_right _ (pow_pos p.pos 2)).trans g⟩
  intro i l
  obtain ⟨h,p,_,_,_,_,y,g⟩ := r.1 i l
  exact ⟨p,y,(Nat.le_self_pow (by decide : (2:ℕ)≠0) _).trans
    ((Nat.le_mul_of_pos_left _ h.pos).trans g)⟩

def Unbounded (j : ℕ) :=
  ∀ L : ℕ,∃ M≥ L,∃ (a q : ℕ → ℕ) (m b : Fin j → ℚ),Chain M L a q ∧ Follows L q m b

theorem long (h : Unbounded j) :
    ∃ (v : Ultrafilter ℕ) (N τ a q : ℕ → ℕ),Data v N τ a q := by
  obtain ⟨d,w⟩ := together j
  obtain ⟨B,t⟩ := eventually_atTop.1 w
  choose M z x y m b r f using h
  obtain ⟨v,s,e⟩ := SigmaChord.positions
  have g : Tendsto (M ∘ level) v atTop :=
    tendsto_atTop.2 fun l => (e l).mono fun n u =>
      (le_trans (Nat.le_add_left l (pos n)) u.le).trans (z _)
  have c : Sample v (M ∘ level) advance (sample x) (sample y) := by
    refine ⟨⟨g,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩,s,fun i => ?_⟩
    · filter_upwards [e i] with n l
      rw [read_sample]
      exact (boxes (r (level n))).1 _ l.le
    · filter_upwards [e i] with n l
      rw [read_sample]
      exact (boxes (r (level n))).2 _ l.le
    · filter_upwards [e i] with n l
      rw [read_sample,read_sample]
      simp only [SigmaTone.Pair,shift,←add_assoc]
      exact (r (level n)).2 _ l
    · filter_upwards [e i] with n l
      rw [read_sample]
      exact ((r (level n)).1 _ l.le).2.2.2.2.1
    · filter_upwards [e i] with n l
      rw [read_sample,read_sample]
      exact ((r (level n)).1 _ l.le).2.2.2.2.2.2.2
  choose Y p k using fun l => t (max (M l) B) (le_max_right _ _) (m l) (b l)
  have hy (n) : level (advance n)=level n := by simp only [advance,level,Nat.unpair_pair]
  refine ⟨_,_,_,_,_,data (j:=j) c
    (menu_of (m:=fun i n => m (level n) i) (b:=fun i n => b (level n) i)
      (fun i n => by simp only [hy]) (fun i n => by simp only [hy]) ?_)
    (Y:=fun n => Y (level n)) (fun n => by rw [hy]) (.of_forall fun n => p _) ?_⟩
  · intro i
    filter_upwards [e i] with n l
    rw [read_sample]
    simp only [shift,←add_assoc]
    exact f _ _ l
  intro i
  filter_upwards [e (i+3),g.eventually (eventually_ge_atTop B)] with n l u
  rw [read_sample,read_sample]
  have z := k (level n)
  rw [max_eq_left (show B≤ M (level n) from u)] at z
  exact z _ _ _ (r _) (f _) _ (by omega : pos n+i+3≤ level n)

#print axioms boxes
#print axioms long
end
end SigmaQuay

/-! Any obstruction to these recurrent field-valued data bounds lengths over the integers. -/

namespace SigmaQuay
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTone (PrimeBox)
open SigmaChord (pos level advance sample read_sample shift)
open SigmaSieve (Chain)
variable {M L j : ℕ} {a q : ℕ → ℕ}

theorem reduce (h : ∀ (v : Ultrafilter ℕ) (N τ a q : ℕ → ℕ),¬Data v N τ a q)
    (j : ℕ) : ∃ B : ℕ,∀ M L a q,Chain M L a q → ∀ m b : Fin j → ℚ,
      Follows L q m b → L≤ B := by
  have f : ¬Unbounded j := by
    intro u
    obtain ⟨v,N,τ,a,q,c⟩ := long u
    exact h _ _ _ _ _ c
  unfold Unbounded at f
  push Not at f
  obtain ⟨l,r⟩ := f
  refine ⟨max l (l^5*(l^5)^2),?_⟩
  intro M L a q e m b z
  rcases le_total M l with y|y
  · have p := Nat.pow_le_pow_left y 5
    exact (SigmaTone.short_box (boxes e).1 (boxes e).2 e.2).trans
      ((Nat.mul_le_mul p (Nat.pow_le_pow_left p 2)).trans (le_max_right _ _))
  refine le_trans (le_of_not_gt (fun k => ?_)) (le_max_left _ _)
  exact r M y a q m b ⟨fun i t => e.1 i (t.trans k.le),fun i t => e.2 i (t.trans k)⟩
    (fun i t => z i (t.trans k))

#print axioms reduce
end
end SigmaQuay
