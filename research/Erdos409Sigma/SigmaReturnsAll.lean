import SigmaArmsAll
import SigmaFibresAll
import SigmaThreeMinAll

/-! With the current and next bases fixed, the varying cofactor is fixed modulo the square of the next base. -/

namespace SigmaReturns
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaTurning (Run)
open SigmaArms (Arm Plane)
open SigmaGridCurve (Curve Hit)

variable {M N B L n d k h i j q r p a b t u v s z c : ℕ}
variable {S T U V : Finset ℕ}
variable {Q A : ℕ → ℕ} {H : ℕ}
variable {D : Finset Plane} {dir : Bool}

def shared (dir : Bool) (p s M q a r : ℕ) : Prop :=
  if dir then a=p ∧ a≤ q else q=p ∧ s≤ a ∧ a≤ s+M ∧ M< r^2

lemma unique (h : Step N q a r b) (g : Step N q t r c)
    (u : s≤ a) (v : a≤ s+M) (w : s≤ t) (l : t≤ s+M) (m : M< r^2) : a=t := by
  have e : (a+1)*phi q ≡ (t+1)*phi q [MOD r^2] := by
    rw [←h.eq,←g.eq]
    simp [Nat.ModEq,Nat.add_mod]
  have f := Nat.ModEq.cancel_right_of_coprime (h.unit_b.2.symm.pow_left 2) e
  have z : a ≡ t [MOD r^2] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) f
  have k := (Nat.ModEq.sub_right u w z).eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem qq (N q r s M : ℕ) :
    ∃ J : Finset (ℕ × ℕ), J.card ≤ 1 ∧ ∀ a b, Step N q a r b →
      s≤ a → a≤ s+M → M< r^2 → (q,a)∈J := by
  by_cases e : ∃ a b, Step N q a r b ∧ s≤ a ∧ a≤ s+M ∧ M< r^2
  · obtain ⟨a,b,h,u,v,m⟩ := e
    refine ⟨{(q,a)},by simp,?_⟩
    intro t c g w l _
    exact mem_singleton.mpr (by rw [unique h g u v w l m])
  exact ⟨∅,by simp,fun a b h u v m => (e ⟨a,b,h,u,v,m⟩).elim⟩

theorem one (n : 36< N) (dir : Bool) (p s M v : ℕ) :
    ∃ J : Finset (ℕ × ℕ), J.card≤13*env N^2 ∧
      ∀ q a r b, Step N q a r b → shared dir p s M q a r → min r b=v → (q,a)∈J := by
  cases dir
  · obtain ⟨K,d,k⟩ := qa N p v
    obtain ⟨L,e,l⟩ := qq N p v s M
    have f := env_one (by omega : 0< N)
    refine ⟨K∪L,(card_union_le _ _).trans (by omega),?_⟩
    intro q a r b g u m
    obtain ⟨rfl,x,y,z⟩ := (show q=p ∧ s≤ a ∧ a≤ s+M ∧ M< r^2 from u)
    rcases le_total r b with j|j
    · rw [min_eq_left j] at m
      subst v
      exact mem_union_right _ (l a b g x y z)
    rw [min_eq_right j] at m
    subst v
    exact mem_union_left _ (k a r g)
  obtain ⟨K,d,k⟩ := aa n p v
  obtain ⟨L,e,l⟩ := aq n p v
  refine ⟨K∪L,(card_union_le _ _).trans (by omega),?_⟩
  intro q a r b g u m
  obtain ⟨rfl,x⟩ := (show a=p ∧ a≤ q from u)
  rcases le_total r b with j|j
  · rw [min_eq_left j] at m
    subst v
    exact mem_union_right _ (l q b g x)
  rw [min_eq_right j] at m
  subst v
  exact mem_union_left _ (k q r g)

#print axioms unique
#print axioms qq
#print axioms one
end
end SigmaReturns

/-! Count exceptions whose successor minimum belongs to a specified finite set. -/

namespace SigmaReturns
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaTurning (Run)
open SigmaArms (Arm Plane)
open SigmaGridCurve (Curve Hit)

variable {M N B L n d k h i j q r p a b t u v s z c : ℕ}
variable {S T U V : Finset ℕ}
variable {Q A : ℕ → ℕ} {H : ℕ}
variable {D : Finset Plane} {dir : Bool}

lemma row (h : SigmaTurning.Row N q a) : Row N q a :=
  ⟨h.primeQ,h.primeA,h.lowQ,h.lowA,h.size⟩

lemma step (w : Run N H Q A) (l : i< H) :
    Step N (Q i) (A i) (Q (i+1)) (A (i+1)) :=
  ⟨row (w.row _ l.le),row (w.row _ l),w.step i l⟩

def Mark (dir : Bool) (p s M : ℕ) (Q A : ℕ → ℕ) (i : ℕ) :=
  shared dir p s M (Q i) (A i) (Q (i+1))

lemma rare (n : 36< N) (w : Run N H Q A) (V : Finset ℕ)
    (m : ∀ i∈S, i< H ∧ Mark dir p s M Q A i ∧ min (Q (i+1)) (A (i+1))∈V) :
    S.card≤ V.card*(13*env N^2) := by
  choose J j g using one n dir p s M
  apply le_trans _ (card_biUnion_le_card_mul V J _ (fun i _ => j i))
  apply card_le_card_of_injOn (fun i => (Q i,A i))
  · intro i e
    obtain ⟨l,u,v⟩ := m i e
    exact mem_biUnion.mpr ⟨_,v,g _ _ _ _ _ (step w l) u rfl⟩
  exact fun i a j b => w.fresh (m i a).1.le (m j b).1.le

lemma cheap (e : 4≤ d) (l : 0< N) (k : D.card^d≤ N)
    (f : (2*n)^d≤ N) (t : (13*env N^2)^d≤ N)
    (v : V.card≤ D.card*(2*n)) (a : S.card≤ V.card*(13*env N^2)) :
    S.card^d≤ N^(d-1) := by
  apply (Nat.pow_le_pow_left (a.trans (Nat.mul_le_mul_right _ v)) _).trans
  rw [mul_pow,mul_pow]
  apply (Nat.mul_le_mul (Nat.mul_le_mul k f) t).trans
  rw [show N*N*N=N^3 by ring]
  exact Nat.pow_le_pow_right l (by omega)

#print axioms row
#print axioms step
#print axioms rare
#print axioms cheap
end
end SigmaReturns

/-! Use the whole-run estimate at time i+1. The exceptional minima there can be counted at time i. -/

namespace SigmaReturns
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaTurning (Run)
open SigmaArms (Arm Plane)
open SigmaGridCurve (Curve Hit)

variable {M N B L n d k h i j q r p a b t u v s z c : ℕ}
variable {S T U V : Finset ℕ}
variable {Q A : ℕ → ℕ} {H : ℕ}
variable {D : Finset Plane} {dir : Bool}

theorem moved (n h : ℕ) (g : 110≤ h) :
    ∀ᶠ N : ℕ in atTop,
    ∀ D : Finset Plane,D.card^(912*h)≤ N → (∀ Y∈D,Curve n Y) →
    ∀ H Q A,Run N H Q A → ∀ dir p s M (S : Finset ℕ),
      (∀ i∈S,i< H ∧ Mark dir p s M Q A i ∧
        ∃ Y∈D, Hit Y (Q (i+1)) (A (i+1))) →
      S.card^(2*(912*h))≤ N^(2*(912*h)-1) := by
  obtain ⟨L,d⟩ := slow (912*h) (by omega)
  filter_upwards [SigmaPlaneVisits.visits n h g,eventually_ge_atTop ((2*n)^(912*h)),
    eventually_ge_atTop (2^(2*(912*h))),eventually_ge_atTop 37,
    eventually_ge_atTop L] with N x y z b l
  intro D c u H Q A w dir p s M S e
  obtain ⟨V,v,r⟩ := x D c u
  let T := S.filter (fun i => min (Q (i+1)) (A (i+1))∈V)
  have a : T.card^(912*h)≤ N^(912*h-1) := by
    apply cheap (by omega) (by omega) c y (d N l) v
    apply rare (by omega) w V (dir:=dir) (p:=p) (s:=s) (M:=M)
    intro i j
    obtain ⟨m,t⟩ := mem_filter.mp j
    exact ⟨(e i m).1,(e i m).2.1,t⟩
  have f : (S\T).card^(912*h)≤ N^(912*h-1) := by
    have eq : ((S\T).image Nat.succ).card=(S\T).card :=
      card_image_of_injective _ Nat.succ_injective
    rw [←eq]
    apply r H Q A w
    intro j hj
    obtain ⟨i,t,rfl⟩ := mem_image.mp hj
    obtain ⟨m,o⟩ := mem_sdiff.mp t
    refine ⟨(e i m).1,Or.inl ?_⟩
    simp only [Nat.add_zero]
    exact ⟨(e i m).2.2,fun l => o (mem_filter.mpr ⟨m,l⟩)⟩
  have k := SigmaPrefixList.double f a (by omega) z
  rwa [sdiff_union_of_subset (show T⊆S from filter_subset _ _)] at k

#print axioms moved
end
end SigmaReturns

/-! Balance the number of short intervals against the saving in the curve estimate. -/

namespace SigmaReturns
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaTurning (Run)
open SigmaArms (Arm Plane)
open SigmaGridCurve (Curve Hit)

variable {M N B L n d k h i j q r p a b t u v s z c : ℕ}
variable {S T U V : Finset ℕ}
variable {Q A : ℕ → ℕ} {H : ℕ}
variable {D : Finset Plane} {dir : Bool}

lemma balance (g : 0< d) (h : 6^(2*d)≤ N) :
    ∃ B, 0< B ∧ N^11≤ B^(22*d) ∧ (B*3)^d≤ N := by
  let R := Nat.nthRoot (2*d) N
  have p : 0< N := (by positivity : 0<6^(2*d)).trans_le h
  have nz : 2*d≠0 := by omega
  have l : 1≤ R := (Nat.le_nthRoot_iff nz).mpr (by rw [one_pow];exact p)
  have u : R^(2*d)≤ N := (Nat.le_nthRoot_iff nz).mp le_rfl
  refine ⟨R+1,by omega,?_,?_⟩
  · rw [show 22*d=2*d*11 by omega,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_nthRoot_add_one nz N).le _
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,mul_comm d 2]
  apply (Nat.pow_le_pow_left (by omega : (R+1)*3≤6*R) _).trans
  rw [mul_pow,sq N]
  exact Nat.mul_le_mul h u

def input (dir : Bool) (Q A : ℕ → ℕ) := if dir then Q else A

lemma identify (l : Mark dir p s M Q A i) :
    (SigmaArms.X dir p (input dir Q A i),SigmaArms.A dir p (input dir Q A i))=(Q i,A i) := by
  cases dir
  · exact Prod.ext (show Q i=p from l.1).symm rfl
  exact Prod.ext rfl (show A i=p from l.1).symm

lemma injective (w : Run N H Q A) (m : ∀ i∈S, i≤ H ∧ Mark dir p s M Q A i) :
    Set.InjOn (input dir Q A) S := by
  intro i u j v e
  apply w.fresh (m i u).1 (m j v).1
  rw [←identify (m _ u).2,←identify (m _ v).2,e]

lemma cell (n : 256≤ N) (g : Step N q a r b) (ne : q≠a) : SigmaRank.Cell N q a r b := by
  refine ⟨n,g.src.qp,g.src.ap,g.dst.qp,g.dst.ap.pos,ne,g.src.lq,g.dst.lq,g.src.cap,?_⟩
  have e := g.eq
  unfold phi at e
  unfold SigmaRank.nextVal
  nlinarith only [e]

#print axioms balance
#print axioms identify
#print axioms injective
#print axioms cell
end
end SigmaReturns

/-! Check the two transitions at each selected time and the derivative criterion for a fixed cofactor. -/

namespace SigmaReturns
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaTurning (Run)
open SigmaArms (Arm Plane)
open SigmaGridCurve (Curve Hit)

variable {M N B L n d k h i j q r p a b t u v s z c : ℕ}
variable {S T U V : Finset ℕ}
variable {Q A : ℕ → ℕ} {H : ℕ}
variable {D : Finset Plane} {dir : Bool}

def Good (H : ℕ) (Q A : ℕ → ℕ) (i : ℕ) :=
  i+2≤ H ∧ Q i≠A i ∧ Q (i+1)≠A (i+1) ∧ Q (i+1)≠A i

def Test (dir : Bool) (p s M H : ℕ) (Q A : ℕ → ℕ) (i : ℕ) :=
  Mark dir p s M Q A i ∧ Good H Q A i ∧
  s≤ input dir Q A i ∧ input dir Q A i≤ s+M ∧ M≤ Q (i+1)*Q (i+2)

lemma good (w : Run N H Q A) (n : 256≤ N) (g : Test dir p s M H Q A i) :
    Arm dir N p (input dir Q A i) (Q (i+1)) (A (i+1)) (Q (i+2)) (A (i+2)) := by
  obtain ⟨l,u,v,d⟩ := g.2.1
  have h := step w (by omega : i< H)
  have r := cell n h u
  have t := cell n (step w (by omega : i+1< H)) v
  have e := identify g.1
  constructor
  · rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2]
    refine ⟨⟨r,fun _ => d⟩,?_⟩
    intro hd _
    subst dir
    have b : A i≤ Q i := g.1.2
    have f := h.src.bound b (by omega)
    unfold disc at f
    have a := Nat.pow_le_pow_left h.dst.lq.le 2
    exact SigmaTwoDirections.regular r (by omega)
  exact ⟨⟨t,by simp⟩,by simp⟩

lemma above (w : Run N H Q A) (g : Test dir p s M H Q A i) : N< p := by
  have h := w.row i (by have := g.2.1.1;omega)
  cases dir
  · exact h.lowQ.trans_eq g.1.1
  exact h.lowA.trans_eq g.1.1

#print axioms good
#print axioms above
end
end SigmaReturns

/-! Count returns to one prime using two additional transitions. No upper bound on the length of the run is needed. -/

namespace SigmaReturns
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaTurning (Run)
open SigmaArms (Arm Plane)
open SigmaGridCurve (Curve Hit)

variable {M N B L n d k h i j q r p a b t u v s z c : ℕ}
variable {S T U V : Finset ℕ}
variable {Q A : ℕ → ℕ} {H : ℕ}
variable {D : Finset Plane} {dir : Bool}

theorem count (dir : Bool) (h : ℕ) (g : 110≤ h) :
    ∀ᶠ N : ℕ in atTop, ∀ H Q A, Run N H Q A →
    ∀ p s M (S : Finset ℕ), (∀ i∈S, Test dir p s M H Q A i) →
      S.card^(2*(912*h))≤ N^(2*(912*h)-1) := by
  obtain ⟨n,L,f⟩ := SigmaArms.indexed dir (22*(912*h))
  filter_upwards [moved n h g,eventually_ge_atTop (L+1),eventually_ge_atTop 256,
    eventually_ge_atTop (6^(2*(912*h)))] with N m l u e
  intro H Q A w p s M S t
  rcases S.eq_empty_or_nonempty with rfl|⟨j,mj⟩
  · rw [card_empty,Nat.zero_pow (by omega)]
    exact Nat.zero_le _
  obtain ⟨B,o,d,b⟩ := balance (by omega) e
  have a := injective (dir:=dir) (S:=S) (p:=p) (s:=s) (M:=M) w
    (fun i v => ⟨by have := (t i v).2.1.1;omega,(t i v).1⟩)
  obtain ⟨D,c,q,r⟩ := f N (by omega) p (above w (t j mj)) B o d s M S
    (input dir Q A) (fun i => Q (i+1)) (fun i => A (i+1)) (fun i => Q (i+2))
    (fun i => A (i+2)) a (fun i v => good w u (t i v)) (fun i v => (t i v).2.2)
  apply m D ((Nat.pow_le_pow_left c _).trans b) q H Q A w dir p s M
  intro i v
  have := (t i v).2.1.1
  exact ⟨by omega,(t i v).1,r i v⟩

lemma first (w : Run N H Q A) (g : Good H Q A i) (l : A i=p) (e : A i≤ Q i) :
    Test true p 0 (N^2) H Q A i := by
  have t := g.1
  have r := row (w.row i (by omega))
  have a := (w.row (i+1) (by omega)).lowQ
  have b := (w.row (i+2) t).lowQ
  exact ⟨⟨l,e⟩,g,Nat.zero_le _,(by rw [zero_add];exact r.base),
    (by rw [sq];exact Nat.mul_le_mul a.le b.le)⟩

lemma second (w : Run N H Q A) (g : Good H Q A i) (l : Q i=p) (e : s≤ A i)
    (f : A i≤ s+N^2) : Test false p s (N^2) H Q A i := by
  have t := g.1
  have a := (w.row (i+1) (by omega)).lowQ
  have b := (w.row (i+2) t).lowQ
  exact ⟨⟨l,e,f,Nat.pow_lt_pow_left a (by decide : 2≠0)⟩,g,e,f,
    (by rw [sq];exact Nat.mul_le_mul a.le b.le)⟩

#print axioms count
#print axioms first
#print axioms second
end
end SigmaReturns

/-! Pass from a bound for each prime to one for a growing list of primes. -/

namespace SigmaReturns
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaTurning (Run)
open SigmaArms (Arm Plane)
open SigmaGridCurve (Curve Hit)

variable {M N B L n d k h i j q r p a b t u v s z c : ℕ}
variable {S T U V : Finset ℕ}
variable {Q A : ℕ → ℕ} {H : ℕ}
variable {D : Finset Plane} {dir : Bool}

lemma many (g : 0< d) (v : V.card^(2*d)≤ N)
    (f : ℕ → ℕ) (m : ∀ i∈S,f i∈V)
    (a : ∀ p∈V,(S.filter fun i => f i=p).card^d≤ N^(d-1)) :
    S.card^(2*d)≤ N^(2*d-1) := by
  rcases V.eq_empty_or_nonempty with e|l
  · have y : S=∅ := eq_empty_of_forall_notMem fun i t => by simpa [e] using m i t
    rw [y,card_empty,Nat.zero_pow (by omega)]
    exact Nat.zero_le _
  let J (p : ℕ) := S.filter fun i => f i=p
  obtain ⟨p,u,w⟩ := exists_max_image V (fun p => (J p).card) l
  have z : S⊆V.biUnion J :=
    fun i k => mem_biUnion.mpr ⟨f i,m _ k,mem_filter.mpr ⟨k,rfl⟩⟩
  have e := (card_le_card z).trans (card_biUnion_le_card_mul _ _ _ w)
  apply (Nat.pow_le_pow_left e _).trans
  rw [mul_pow,mul_comm 2 d,pow_mul (J p).card]
  rw [mul_comm 2 d] at v
  apply (Nat.mul_le_mul v (Nat.pow_le_pow_left (a p u) 2)).trans
  rw [←pow_mul,←pow_succ',show (d-1)*2+1=d*2-1 by omega]

def Fits (N : ℕ) (s : ℕ → ℕ) (q a : ℕ) := a≤ q ∨ s q≤ a ∧ a≤ s q+N^2

theorem small_minima (h : ℕ) (g : 110≤ h) :
    ∀ᶠ N : ℕ in atTop, ∀ H Q A, Run N H Q A → ∀ (s : ℕ → ℕ) (V : Finset ℕ),
      V.card^(2*(2*(912*h)))≤ N → ∀ S : Finset ℕ,
      (∀ i∈S, Good H Q A i ∧ Fits N s (Q i) (A i) ∧ min (Q i) (A i)∈V) →
      S.card^(2*(2*(2*(912*h))))≤ N^(2*(2*(2*(912*h)))-1) := by
  filter_upwards [count true h g,count false h g,
    eventually_ge_atTop (2^(2*(2*(2*(912*h)))))] with N f j x
  intro H Q A w s V v S e
  let T := S.filter (fun i => A i≤ Q i)
  have a : T.card^(2*(2*(912*h)))≤ N^(2*(2*(912*h))-1) := by
    apply many (by omega) v A
    · intro i u
      obtain ⟨k,l⟩ := mem_filter.mp u
      simpa only [min_eq_right l] using (e i k).2.2
    intro p _
    apply f H Q A w p 0 (N^2)
    intro i u
    obtain ⟨k,l⟩ := mem_filter.mp u
    obtain ⟨b,y⟩ := mem_filter.mp k
    exact first w (e i b).1 l y
  have b : (S\T).card^(2*(2*(912*h)))≤ N^(2*(2*(912*h))-1) := by
    apply many (by omega) v Q
    · intro i u
      obtain ⟨k,l⟩ := mem_sdiff.mp u
      have r : Q i< A i := lt_of_not_ge fun y => l (mem_filter.mpr ⟨k,y⟩)
      simpa only [min_eq_left r.le] using (e i k).2.2
    intro p _
    apply j H Q A w p (s p) (N^2)
    intro i u
    obtain ⟨k,l⟩ := mem_filter.mp u
    obtain ⟨k,o⟩ := mem_sdiff.mp k
    have d := (e i k).2.1.resolve_left fun y => o (mem_filter.mpr ⟨k,y⟩)
    rw [l] at d
    exact second w (e i k).1 l d.1 d.2
  have k := SigmaPrefixList.double b a (by omega) x
  rwa [sdiff_union_of_subset (show T⊆S from filter_subset _ _)] at k

#print axioms many
#print axioms small_minima
end
end SigmaReturns

/-! Single visits to arbitrary moving curves. On a full vertical fibre with smaller base we only require membership in a designated interval for the cofactor. -/

namespace SigmaReturns
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaTurning (Run)
open SigmaArms (Arm Plane)
open SigmaGridCurve (Curve Hit)
open SigmaFibres (Occurs ProperAt)
open SigmaRigidPaths (OnAny)

variable {M N B L n d k h i j q r p a b t u v s z c : ℕ}
variable {S T U V : Finset ℕ}
variable {Q A : ℕ → ℕ} {H : ℕ}
variable {D : Finset Plane} {dir : Bool}

lemma reduce {x y : ℕ} (u : 0< x) (e : x≤ y) (a : B^y≤ N) : B^x≤ N := by
  rcases Nat.eq_zero_or_pos B with rfl|p
  · rw [Nat.zero_pow u]
    exact Nat.zero_le _
  exact (Nat.pow_le_pow_right p e).trans a

lemma combine (v : V.card≤ D.card*(2*n)) (g : D.card^(2*d)≤ N) (l : (2*n)^(2*d)≤ N) :
    V.card^d≤ N := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,mul_comm d 2,sq N]
  apply (Nat.pow_le_pow_left v _).trans
  rw [mul_pow]
  exact Nat.mul_le_mul g l

def Visit (D : Finset Plane) (N H : ℕ) (s : ℕ → ℕ) (Q A : ℕ → ℕ) (i : ℕ) :=
  i≤ H ∧ (Occurs D Q A i ∨ Good H Q A i ∧ Fits N s (Q i) (A i) ∧ OnAny D (Q i) (A i))

theorem curves (n h : ℕ) (g : 110≤ h) :
    ∀ᶠ N : ℕ in atTop,
    ∀ D : Finset Plane,D.card^(8*(912*h))≤ N → (∀ Y∈D,Curve n Y) →
    ∀ H Q A,Run N H Q A → ∀ (s : ℕ → ℕ) (S : Finset ℕ),
      (∀ i∈S, Visit D N H s Q A i) →
        S.card^(16*(912*h))≤ N^(16*(912*h)-1) := by
  filter_upwards [SigmaPlaneVisits.visits n h g,SigmaFibres.bound n h g,
    small_minima h g,eventually_ge_atTop ((2*n)^(8*(912*h))),
    eventually_ge_atTop (2^(16*(912*h))),eventually_ge_atTop 1] with N x y z b l o
  intro D d u H Q A w s S e
  have k : D.card^(912*h)≤ N := reduce (by omega) (by omega) d
  obtain ⟨V,v,r⟩ := x D k u
  have vc : V.card^(2*(2*(912*h)))≤ N := by
    apply combine v
    · rwa [show 2*(2*(2*(912*h)))=8*(912*h) by omega]
    rwa [show 2*(2*(2*(912*h)))=8*(912*h) by omega]
  let T := S.filter (fun i => Occurs D Q A i)
  have a : T.card^(2*(912*h))≤ N^(2*(912*h)-1) :=
    y D k u H Q A w T (fun i t => ⟨(e i (mem_filter.mp t).1).1,(mem_filter.mp t).2⟩)
  let U := (S\T).filter (fun i => min (Q i) (A i)∈V)
  have rest (i) (j : i∈S\T) :
      i≤ H ∧ Good H Q A i ∧ Fits N s (Q i) (A i) ∧ OnAny D (Q i) (A i) := by
    obtain ⟨m,t⟩ := mem_sdiff.mp j
    exact ⟨(e i m).1,(e i m).2.resolve_left fun h => t (mem_filter.mpr ⟨m,h⟩)⟩
  have q : U.card^(8*(912*h))≤ N^(8*(912*h)-1) := by
    rw [show 8*(912*h)=2*(2*(2*(912*h))) by omega]
    apply z H Q A w s V vc
    intro i j
    obtain ⟨m,t⟩ := mem_filter.mp j
    exact ⟨(rest _ m).2.1,(rest _ m).2.2.1,t⟩
  have f : ((S \ T) \ U).card^(912*h)≤ N^(912*h-1) := by
    apply r H Q A w
    intro i j
    obtain ⟨m,t⟩ := mem_sdiff.mp j
    refine ⟨(rest _ m).1,Or.inl ?_⟩
    simp only [Nat.add_zero]
    exact ⟨(rest _ m).2.2.2,fun h => t (mem_filter.mpr ⟨m,h⟩)⟩
  have c := SigmaPrefixList.double (SigmaPrefixList.relax o (by omega) f (by omega)) a
    (by omega) (reduce (by omega) (by omega) l)
  have t := SigmaPrefixList.double (SigmaPrefixList.relax o (by omega) c (by omega)) q
    (by omega) (by rwa [show 2*(8*(912*h))=16*(912*h) by omega])
  have su : U⊆S\T := filter_subset _ _
  have st : T⊆S := filter_subset _ _
  rw [union_right_comm,sdiff_union_of_subset su,sdiff_union_of_subset st,
    show 2*(8*(912*h))=16*(912*h) by omega] at t
  exact t

#print axioms reduce
#print axioms combine
#print axioms curves
end
end SigmaReturns

/-! The next squared prime cannot equal the current cofactor anywhere in the prime box. -/

namespace SigmaReturns
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaTurning (Run)
open SigmaArms (Arm Plane)
open SigmaGridCurve (Curve Hit)
open SigmaFibres (Occurs ProperAt)
open SigmaRigidPaths (OnAny)

variable {M N B L n d k h i j q r p a b t u v s z c : ℕ}
variable {S T U V : Finset ℕ}
variable {Q A : ℕ → ℕ} {H : ℕ}
variable {D : Finset Plane} {dir : Bool}

lemma distinct (g : Step N q a r b) (n : 2≤ N) : r≠a := by
  rintro rfl
  have gr := g.dst.qp
  have l := g.src.la
  have x := g.src.lq
  have t : r^2 ∣ r*(q*(q+1))+(q*(q+1)+r) := by
    have e := g.eq
    unfold phi at e
    rw [show r*(q*(q+1))+(q*(q+1)+r)=b*r^2 by nlinarith only [e]]
    exact Nat.dvd_mul_left _ _
  have j := dvd_trans (dvd_pow_self r (by decide : 2≠0)) t
  have d : r∣q*(q+1) :=
    (Nat.dvd_add_left (dvd_refl r)).mp ((Nat.dvd_add_right (Nat.dvd_mul_right r _)).mp j)
  have y := (Nat.dvd_add_right (by simpa only [sq] using
    (mul_dvd_mul_left r d : r*r∣r*(q*(q+1))) : r^2∣r*(q*(q+1)))).mp t
  rcases gr.dvd_mul.mp d with e|e
  · have eq := (Nat.prime_dvd_prime_iff_eq gr g.src.qp).mp e
    subst q
    rw [show r*(r+1)+r=r^2+r*2 by ring] at y
    have z := (Nat.dvd_add_right (dvd_refl (r^2))).mp y
    rw [sq] at z
    have := Nat.le_of_dvd (by decide : 0<2) (Nat.dvd_of_mul_dvd_mul_left gr.pos z)
    omega
  have z : r^2∣q*(q+1)+(q+1) := by
    rw [show q*(q+1)+(q+1)=(q+1)^2 by ring]
    exact pow_dvd_pow_of_dvd e 2
  have m : r ≡ q+1 [MOD r^2] :=
    Nat.ModEq.add_left_cancel (Nat.ModEq.refl (q*(q+1)))
      ((Nat.modEq_zero_iff_dvd.mpr y).trans (Nat.modEq_zero_iff_dvd.mpr z).symm)
  have u : r=q+1 := m.eq_of_lt_of_lt (by nlinarith)
    (by nlinarith [g.src.base, Nat.pow_le_pow_left (show N+1≤ r by omega) 2])
  have p := Nat.odd_iff.mp (gr.odd_of_ne_two (by omega))
  have v := Nat.odd_iff.mp (g.src.qp.odd_of_ne_two (by omega))
  omega

#print axioms distinct
end
end SigmaReturns

/-! A diagonal or horizontal line is proper when the base is the smaller coordinate. Remove repeated factors at either of the first two times. -/

namespace SigmaReturns
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaTurning (Run)
open SigmaArms (Arm Plane)
open SigmaGridCurve (Curve Hit)
open SigmaFibres (Occurs ProperAt)
open SigmaRigidPaths (OnAny)
open Polynomial

variable {M N B L n d k h i j q r p a b t u v s z c : ℕ}
variable {S T U V : Finset ℕ}
variable {Q A : ℕ → ℕ} {H : ℕ}
variable {D : Finset Plane} {dir : Bool}
variable {P : ℤ[X]}

def graph (P : ℤ[X]) : Plane := X-C P

lemma line (l : P.natDegree≤1) : Curve 2 (graph P) := by
  unfold graph
  refine ⟨X_sub_C_ne_zero _,by rw [natDegree_X_sub_C];omega,?_⟩
  intro j
  rw [coeff_sub,coeff_X,coeff_C]
  by_cases z : j=0
  · subst j
    simp
    omega
  simp only [ite_eq_right z,sub_zero]
  split <;> simp

lemma proper (e : P.eval (q:ℤ)=(a:ℤ)) (l : q≤ a) :
    SigmaFibres.Proper (graph P) q a := by
  refine ⟨?_,fun _ => ?_,fun j => (j.not_ge l).elim⟩
  · rw [SigmaAtlas.ZeroAt,graph,evalEval_sub,evalEval_X,evalEval_C,e,sub_self]
  rw [SigmaFibres.rowQ,graph,Polynomial.map_sub,map_X,map_C]
  exact X_sub_C_ne_zero _

lemma diag (h : ℕ) (g : 110≤ h) :
    ∀ᶠ N : ℕ in atTop, ∀ H Q A, Run N H Q A → ∀ S : Finset ℕ,
      (∀ i∈S, i≤ H ∧ Q i=A i) → S.card^(2*(912*h))≤ N^(2*(912*h)-1) := by
  filter_upwards [SigmaFibres.bound 2 h g,eventually_ge_atTop 1] with N f l
  intro H Q A w S m
  apply f {graph X} (by simpa using l) (by
    intro Y u
    rw [mem_singleton.mp u]
    exact line (by simp)) H Q A w
  intro i u
  obtain ⟨k,e⟩ := m i u
  exact ⟨k,Or.inl ⟨graph X,mem_singleton_self _,proper (by simp [e]) e.le⟩⟩

lemma bad (n : 2≤ N) (w : Run N H Q A) (m : ∀ i∈S,i≤ H ∧ ¬Good H Q A i) :
    ∃ T : Finset ℕ,(∀ i∈T,i≤ H ∧ Q i=A i) ∧ S.card≤(T.card+1)*2 := by
  let T := (range (H+1)).filter fun i => Q i=A i
  let U := insert H T
  refine ⟨T,fun i u => ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp u).1),
    (mem_filter.mp u).2⟩,?_⟩
  have sub : S⊆U∪U.image Nat.pred := by
    intro i j
    obtain ⟨l,e⟩ := m i j
    by_cases r : i=H
    · exact mem_union_left _ (mem_insert.mpr (.inl r))
    by_cases t : Q i=A i
    · exact mem_union_left _ (mem_insert.mpr (.inr
        (mem_filter.mpr ⟨mem_range.mpr (by omega),t⟩)))
    apply mem_union_right
    refine mem_image.mpr ⟨i+1,?_,rfl⟩
    refine mem_insert.mpr (or_iff_not_imp_left.mpr fun z => ?_)
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    by_contra f
    exact e ⟨by omega,t,f,distinct (step w (by omega : i< H)) n⟩
  have a := (card_le_card sub).trans (card_union_le _ _)
  have b : (U.image Nat.pred).card≤ U.card := card_image_le
  have c : U.card≤ T.card+1 := card_insert_le _ _
  omega

#print axioms line
#print axioms proper
#print axioms diag
#print axioms bad
end
end SigmaReturns

/-! All indices are allowed, including the last two and indices where a row has two equal coordinates. -/

namespace SigmaReturns
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaTurning (Run)
open SigmaArms (Arm Plane)
open SigmaGridCurve (Curve Hit)
open SigmaFibres (Occurs ProperAt)
open SigmaRigidPaths (OnAny)
open Polynomial

variable {M N B L n d k h i j q r p a b t u v s z c : ℕ}
variable {S T U V : Finset ℕ}
variable {Q A : ℕ → ℕ} {H : ℕ}
variable {D : Finset Plane} {dir : Bool}
variable {P : ℤ[X]}

def Meet (D : Finset Plane) (N : ℕ) (s : ℕ → ℕ) (Q A : ℕ → ℕ) (i : ℕ) :=
  Occurs D Q A i ∨ Fits N s (Q i) (A i) ∧ OnAny D (Q i) (A i)

theorem unrestricted (n h : ℕ) (g : 110≤ h) :
    ∀ᶠ N : ℕ in atTop,
    ∀ D : Finset Plane,D.card^(8*(912*h))≤ N → (∀ Y∈D,Curve n Y) →
    ∀ H Q A,Run N H Q A → ∀ (s : ℕ → ℕ) (S : Finset ℕ),
      (∀ i∈S,i≤ H ∧ Meet D N s Q A i) →
        S.card^(32*(912*h))≤ N^(32*(912*h)-1) := by
  filter_upwards [curves n h g,diag h g,eventually_ge_atTop 2,
    eventually_ge_atTop ((2*(2+2))^(4*(2*(912*h)))),
    eventually_ge_atTop (2^(32*(912*h)))] with N f j u k l
  intro D d t H Q A w s S e
  let T := S.filter (Good H Q A)
  have r : T.card^(16*(912*h))≤ N^(16*(912*h)-1) := by
    apply f D d t H Q A w s
    intro i a
    obtain ⟨a,b⟩ := mem_filter.mp a
    exact ⟨(e _ a).1,(e _ a).2.imp_right fun z => ⟨b,z⟩⟩
  have v : (S\T).card^(16*(912*h))≤ N^(16*(912*h)-1) := by
    obtain ⟨E,z,x⟩ := bad (S:=S\T) u w (by
      intro i a
      obtain ⟨a,b⟩ := mem_sdiff.mp a
      exact ⟨(e _ a).1,fun c => b (mem_filter.mpr ⟨a,c⟩)⟩)
    have h1 := SigmaVisitCounts.charge (n:=2) (by omega) k (j H Q A w E z)
      (x.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
    exact SigmaPrefixList.relax (by omega) (by omega) h1 (by omega)
  rw [show 32*(912*h)=2*(16*(912*h)) by omega] at l ⊢
  have c := SigmaPrefixList.double v r (by omega) l
  rwa [sdiff_union_of_subset (show T⊆S from filter_subset _ _)] at c

theorem returns (h : ℕ) (g : 110≤ h) :
    ∀ᶠ N : ℕ in atTop, ∀ H Q A,Run N H Q A → ∀ p q s (S : Finset ℕ),
      (∀ i∈S,i≤ H ∧ (A i=p ∨ Q i=q ∧ s≤ A i ∧ A i≤ s+N^2)) →
      S.card^(32*(912*h))≤ N^(32*(912*h)-1) := by
  filter_upwards [unrestricted 2 h g,eventually_ge_atTop (2^(8*(912*h)))] with N f l
  intro H Q A w p q s S e
  obtain ⟨Y,y,a⟩ := SigmaGridCurve.line q 0
  let Z := graph (C (p:ℤ))
  let D : Finset Plane := {Y,Z}
  have d : D.card≤2 := (card_insert_le _ _).trans (by simp)
  have u : ∀ R∈D, Curve 2 R := by
    intro R m
    rcases mem_insert.mp m with rfl|b
    · exact y
    rw [mem_singleton.mp b]
    exact line (by simp)
  apply f D ((Nat.pow_le_pow_left d _).trans l) u H Q A w (fun _ => s)
  intro i hi
  refine ⟨(e _ hi).1,?_⟩
  rcases (e _ hi).2 with v|⟨v,m,t⟩
  · have ev : (C (p:ℤ)).eval (Q i:ℤ)=(A i:ℤ) := by rw [eval_C,v]
    rcases le_total (Q i) (A i) with b|b
    · exact Or.inl (Or.inl ⟨Z,by simp [D],proper ev b⟩)
    refine Or.inr ⟨Or.inl b,Z,by simp [D],?_⟩
    rw [SigmaAtlas.ZeroAt,show Z=X-C (C (p:ℤ)) from rfl,evalEval_sub,evalEval_X,
      evalEval_C,ev,sub_self]
  refine Or.inr ⟨Or.inr ⟨m,t⟩,Y,by simp [D],?_⟩
  rw [v]
  exact a _

#print axioms unrestricted
#print axioms returns
end
end SigmaReturns
