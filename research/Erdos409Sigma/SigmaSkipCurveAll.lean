import SigmaSplitModuliAll
import SigmaArmsAll

/-! Each cofactor is the variable in two affine expressions. Its base is an earlier coordinate in the list. -/

namespace SigmaSkipCurve
noncomputable section
open scoped Classical
open SigmaRank SigmaParallelGaps SigmaGridCurve SigmaSplitModuli
open SigmaArms (Plane side shift spread bin width_bin)
open Finset

variable {k N M u v r b t B : ℕ} {J : Type} [Fintype J]

structure Pair (N u v r b : ℕ) : Prop where
  n : 1≤ N
  upos : 0< u
  vpos : 0< v
  large : N^4≤ u*v
  uv : u.Coprime v
  low : N< r
  pos : 0< b
  cap : b*r^2≤ N^5
  left : u∣up r b
  right : v∣nextVal r b
  unit : v.Coprime (lo r b)

lemma dim (h : Pair N u v r b) :
    0< r ∧ r≤ N^5 ∧ b≤ N^3 ∧ r*b≤ N^4 := by
  have p := h.n
  have q := h.low
  have z : 0< r := by omega
  refine ⟨z,?_,?_,?_⟩
  · exact (Nat.le_self_pow (by decide : 2≠0) _).trans
      ((Nat.le_mul_of_pos_left _ h.pos).trans h.cap)
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos p 2)
    rw [←pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q.le 2)).trans h.cap
  apply Nat.le_of_mul_le_mul_left _ p
  rw [←pow_succ']
  exact (Nat.mul_le_mul_right _ q.le).trans
    ((show r*(r*b)=b*r^2 by ring).le.trans h.cap)

def ptr : Slot J → Option (Slot J) := side (fun _ => none) (fun j => some (left j))
def mult (u : ℕ) : Slot J → ℕ := side (fun _ => 1) (fun _ => u)
def vec (N : ℕ) (x a : J → ℕ) := fill N (fun i => (x i,a i))
def cost (N u v : ℕ) (x a : J → ℕ) := (N*(u*v))*mass (vec N x a)

omit [Fintype J] in
lemma prior [LinearOrder J] : Before (@ptr J) := by
  intro i j h
  obtain ⟨k,rfl⟩ := (toLex : J ⊕ J ≃ Slot J).surjective i
  rcases k with k|k
  · change none=some j at h
    contradiction
  change some (left k)=some j at h
  rw [←Option.some.inj h]
  exact Sum.Lex.inl_lt_inr k k

lemma weight_eq (u v : ℕ) : weight (@mult J u) (mult v)=(u*v)^Fintype.card J := by
  rw [weight,product]
  change (∏ _ : J, (1:ℕ)*1) * (∏ _ : J,u*v) = _
  simp

#print axioms dim
#print axioms prior
#print axioms weight_eq
end
end SigmaSkipCurve

/-! The product of all inputs and a single copy of both moduli covers the required prime support. -/

namespace SigmaSkipCurve
noncomputable section
open scoped Classical
open SigmaRank SigmaParallelGaps SigmaGridCurve SigmaSplitModuli
open SigmaArms (Plane side shift spread bin width_bin)
open Finset

variable {k N M u v r b t B : ℕ}
variable {J : Type} [Fintype J] {x a : J → ℕ}

omit [Fintype J] in
lemma pos_cap (h : ∀ i, Pair N u v (x i) (a i)) (n : 1≤ N) (j : Option (Slot J)) :
    0< vec N x a j ∧ vec N x a j≤ N^5 := by
  rcases j with _|l
  · exact ⟨n,Nat.le_self_pow (by decide : 5≠0) N⟩
  obtain ⟨k,rfl⟩ := (toLex : J ⊕ J ≃ Slot J).surjective l
  rcases k with i|i
  · exact ⟨(dim (h i)).1,(dim (h i)).2.1⟩
  exact ⟨(h i).pos,(dim (h i)).2.2.1.trans (Nat.pow_le_pow_right n (by decide))⟩

lemma rules (h : ∀ i, Pair N u v (x i) (a i)) (j : Slot J) :
    Rule (cost N u v x a) (src ptr (vec N x a) j) (vec N x a (some j)) (mult u j) (mult v j) := by
  have dvd : vec N x a (some j)∣cost N u v x a :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i => vec N x a (some i)) (mem_univ j)) _
  obtain ⟨k,rfl⟩ := (toLex : J ⊕ J ≃ Slot J).surjective j
  rcases k with i|i
  · exact ⟨one_pos,(dim (h i)).1,dvd,one_dvd _,one_dvd _,one_pos,one_pos,
      Nat.coprime_one_left _,one_dvd _,one_dvd _,Nat.coprime_one_left _⟩
  have dv : u*v∣cost N u v x a := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  exact ⟨(dim (h i)).1,(h i).pos,dvd,dvd_trans (dvd_mul_right ..) dv,dvd_trans (dvd_mul_left ..) dv,
    (h i).upos,(h i).vpos,(h i).uv,(h i).left,(h i).right,(h i).unit⟩

lemma price (h : ∀ i, Pair N u v (x i) (a i)) (i : J) : 0< cost N u v x a := by
  exact mul_pos (mul_pos (h i).n (mul_pos (h i).upos (h i).vpos))
    (prod_pos fun j _ => (pos_cap h (h i).n (some j)).1)

#print axioms pos_cap
#print axioms rules
#print axioms price
end
end SigmaSkipCurve

/-! Subtract the least base in every later base coordinate, retaining the full cofactor coordinates. -/

namespace SigmaSkipCurve
noncomputable section
open scoped Classical
open SigmaRank SigmaParallelGaps SigmaGridCurve SigmaSplitModuli
open SigmaArms (Plane side shift spread bin width_bin)
open Finset

variable {k N M u v r b t B : ℕ}
variable {x a : Fin (k+1) → ℕ}

lemma inc (h : ∀ i, Pair N u v (x i) (a i)) (l : ∀ j,j≠0 → x 0< x j) :
    Increasing shift (vec N x a) := by
  intro j
  obtain ⟨i,rfl⟩ := (toLex : Fin (k+1) ⊕ Fin (k+1) ≃ _).surjective j
  rcases i with i|i
  · change (if i=0 then none else some (left (0 : Fin (k+1)))).elim 0
        (fun j => vec N x a (some j)) < x i
    by_cases e : i=0
    · rw [ite_eq_left e]
      exact (dim (h i)).1
    rw [ite_eq_right e]
    exact l i e
  exact (h i).pos

lemma gaps_eq (N : ℕ) (x a : Fin (k+1) → ℕ) :
    mass (gaps shift (vec N x a))=x 0*a 0*∏ j : Fin k,(x j.succ-x 0)*a j.succ := by
  have h : mass (gaps shift (vec N x a))=spread x*(∏ j,a j) := by
    unfold mass
    rw [product,Fin.prod_univ_succ]
    congr 1
  rw [h,spread,Fin.prod_univ_succ a,Finset.prod_mul_distrib]
  ring

lemma budget (h : ∀ i, Pair N u v (x i) (a i)) (exp : N^6≤ B^k)
    (room : ∀ j,j≠0 → B*(x j-x 0)*a j≤ u*v) :
    N^2 * mass (gaps shift (vec N x a)) ≤ (u*v)^k := by
  have l : N^2*(x 0*a 0)≤ B^k := (Nat.mul_le_mul_left _ (dim (h 0)).2.2.2).trans
    ((show N^2*N^4=N^6 by ring).le.trans exp)
  rw [gaps_eq,←mul_assoc]
  apply (Nat.mul_le_mul_right _ l).trans
  have z := prod_le_prod (s:=univ)
    (fun i (_ : i∈univ) => room (Fin.succ i) (Fin.succ_ne_zero i))
  simp only [mul_assoc,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_pow] at z ⊢
  exact z

theorem test (h : ∀ i, Pair N u v (x i) (a i)) (l : ∀ j,j≠0 → x 0< x j)
    (exp : N^6≤ B^k) (room : ∀ j,j≠0 → B*(x j-x 0)*a j≤ u*v) :
    Test ptr shift N (vec N x a) (cost N u v x a) (mult u) (mult v) := by
  refine ⟨(h 0).n,fun j => (pos_cap h (h 0).n j).1,fun j => (pos_cap h (h 0).n j).2,
    price h 0,dvd_mul_of_dvd_left (dvd_mul_right ..) _,prior,SigmaArms.before _,
    inc h l,rules h,?_⟩
  rw [weight_eq,Fintype.card_fin,pow_succ,cost]
  calc
    _ = (N^2*mass (gaps shift (vec N x a)))*(u*v)*mass (vec N x a) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (budget h exp room))

#print axioms inc
#print axioms gaps_eq
#print axioms budget
#print axioms test
end
end SigmaSkipCurve

/-! Every ordered family in a narrow band obeys a single polynomial law and is covered by three proper curves. -/

namespace SigmaSkipCurve
noncomputable section
open scoped Classical
open SigmaRank SigmaParallelGaps SigmaGridCurve SigmaSplitModuli
open SigmaArms (Plane side shift spread bin width_bin)
open Finset

variable {k N M u v r b t B i j : ℕ}

theorem narrow (k : ℕ) :
    ∃ n L : ℕ, ∀ N> L, ∀ B : ℕ,N^6≤ B^k → ∀ u v (S : Finset ℕ) (b : ℕ → ℕ),
      (∀ i∈S, Pair N u v i (b i)) →
      (∀ i∈S, ∀ j∈S, i< j → B*(j-i)*b j≤ u*v) →
      ∃ D : Finset Plane, D.card≤3 ∧ (∀ Y∈D, Curve n Y) ∧
        ∀ i∈S, ∃ Y∈D, Hit Y i (b i) := by
  obtain ⟨P,hP,M,w⟩ := SigmaSplitModuli.uniform (@ptr (Fin (k+1))) shift
  obtain ⟨F,hF,g⟩ := integral P hP
  obtain ⟨n,L,G⟩ := grid F hF (0 : Fin (k+1))
  refine ⟨n,max M L,?_⟩
  intro N hN B d u v S b a r
  apply G N (by omega) S id b
  intro x s l
  have e := test (x:=x) (a:=b ∘ x) (fun i => a (x i) (s i)) l d
    (fun i t => r _ (s 0) _ (s i) (l i t))
  have t := w N (by omega) _ _ _ _ e
  unfold holds SigmaGridCurve.test
  apply g
  simp only [Int.cast_natCast]
  exact t

def band (N B i : ℕ) := min (B^2) (bin N 0 B i)

lemma band_eq (h : Pair N u v j b) (e : band N B i=band N B j) :
    B*(j-i)*b≤ u*v := by
  by_cases z : B*N≤ j
  · apply le_trans _ h.large
    apply Nat.le_of_mul_le_mul_left _ h.n
    rw [←pow_succ']
    apply le_trans _ h.cap
    calc
      _ = B*N*(j-i)*b := by ring
      _ ≤ j*j*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul z (Nat.sub_le j i))
      _ = _ := by ring
  have y : bin N 0 B j< B^2 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos N)).mpr
    rw [Nat.sub_zero,sq,mul_assoc]
    have p : 0< B := Nat.pos_of_mul_pos_right (by omega : 0< B*N)
    apply Nat.mul_lt_mul_of_pos_left _ p
    rw [Nat.mul_succ]
    omega
  unfold band at e
  rw [min_eq_right y.le] at e
  have p : bin N 0 B j=bin N 0 B i := by omega
  apply (Nat.mul_le_mul (width_bin (Nat.zero_le i) p) (dim h).2.2.1).trans
  rw [←pow_succ']
  exact h.large

#print axioms narrow
#print axioms band_eq
end
end SigmaSkipCurve

/-! A single band suffices for all large bases. There are at most B squared other bands. -/

namespace SigmaSkipCurve
noncomputable section
open scoped Classical
open SigmaRank SigmaParallelGaps SigmaGridCurve SigmaSplitModuli
open SigmaArms (Plane side shift spread bin width_bin)
open Finset

variable {k N M u v r b t B i j : ℕ}

theorem partition (k : ℕ) :
    ∃ n L : ℕ, ∀ N> L, ∀ B : ℕ,N^6≤ B^k → ∀ u v (S : Finset ℕ) (b : ℕ → ℕ),
      (∀ i∈S, Pair N u v i (b i)) →
      ∃ D : Finset Plane, D.card≤(B^2+1)*3 ∧ (∀ Y∈D, Curve n Y) ∧
        ∀ i∈S, ∃ Y∈D, Hit Y i (b i) := by
  obtain ⟨n,L,f⟩ := narrow k
  refine ⟨n,L,?_⟩
  intro N hN B e u v S b a
  let T (l : ℕ) := S.filter (fun i => band N B i=l)
  have each (l : ℕ) : ∃ D : Finset Plane, D.card≤3 ∧ (∀ Y∈D, Curve n Y) ∧
      ∀ i∈T l, ∃ Y∈D, Hit Y i (b i) := by
    apply f N hN B e u v (T l) b (fun i w => a i (mem_filter.mp w).1)
    intro i hi j hj _
    exact band_eq (a j (mem_filter.mp hj).1)
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  choose D d g w using each
  refine ⟨(range (B^2+1)).biUnion D,?_,?_,?_⟩
  · simpa only [card_range] using card_biUnion_le_card_mul (range (B^2+1)) D 3 (fun l _ => d l)
  · intro Y m
    obtain ⟨l,_,j⟩ := mem_biUnion.mp m
    exact g l Y j
  intro i r
  have q : band N B i< B^2+1 := Nat.lt_succ_of_le (min_le_left _ _)
  obtain ⟨Y,l,h⟩ := w (band N B i) i (mem_filter.mpr ⟨r,rfl⟩)
  exact ⟨Y,mem_biUnion.mpr ⟨_,mem_range.mpr q,l⟩,h⟩

lemma balance (p : 0< t) (n : 24^(2*t)≤ N) :
    ∃ B, N^6≤ B^(24*t) ∧ ((B^2+1)*3)^t≤ N := by
  have pn : 0< N := (by positivity : 0<24^(2*t)).trans_le n
  have nz : 4*t≠0 := by omega
  let R := Nat.nthRoot (4*t) N
  have a : 1≤ R := (Nat.le_nthRoot_iff nz).mpr (by rw [one_pow];exact pn)
  have e : R^(4*t)≤ N := (Nat.le_nthRoot_iff nz).mp le_rfl
  refine ⟨R+1,?_,?_⟩
  · rw [show 24*t=4*t*6 by omega,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_nthRoot_add_one nz N).le _
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,mul_comm t 2]
  apply (Nat.pow_le_pow_left (show ((R+1)^2+1)*3≤24*R^2 by nlinarith) _).trans
  rw [mul_pow,←pow_mul,show 2*(2*t)=4*t by omega,sq N]
  exact Nat.mul_le_mul n e

#print axioms partition
#print axioms balance
end
end SigmaSkipCurve

/-! Allow an arbitrary number of second coordinates over each base. The vertical anchor line covers every tie. -/

namespace SigmaSkipCurve
noncomputable section
open scoped Classical
open SigmaRank SigmaParallelGaps SigmaGridCurve SigmaSplitModuli
open SigmaArms (Plane side shift spread bin width_bin)
open Finset

variable {k N M u v r b t B i j : ℕ}

variable {I : Type} [DecidableEq I] {j₀ : I} {p : I → ℕ × ℕ} {F : Law I}
variable {R : ℕ → ℕ → Prop} {n : ℕ}

lemma change_slots (h : Width F n) (z : holds F N p≠0)
    (rich : ∀ Q,Curve (n+2) Q → ∃ x y, R x y ∧ ¬Hit Q x y)
    (J : Finset I) (l : j₀∉J) :
    ∃ g : I → ℕ × ℕ,holds F N g≠0 ∧ g j₀=p j₀ ∧ ∀ j∈J,R (g j).1 (g j).2 := by
  induction J using Finset.induction_on with
  | empty => exact ⟨p,z,rfl,by simp⟩
  | @insert i J e ih =>
    rw [mem_insert,not_or] at l
    obtain ⟨g,a,u,w⟩ := ih l.2
    obtain ⟨Q,q,v⟩ := slice h a i
    obtain ⟨x,y,r,t⟩ := rich Q q
    refine ⟨Function.update g i (x,y),fun b => t (v x y b),?_,?_⟩
    · rwa [Function.update_of_ne l.1]
    intro j hj
    rcases mem_insert.mp hj with rfl|m
    · rw [Function.update_self]
      exact r
    rw [Function.update_of_ne (show j≠i by rintro rfl;contradiction)]
    exact w j m

variable [Fintype I]

lemma tail (h : Width F n) (z : holds F N p≠0) (t : R (p j₀).1 (p j₀).2)
    (all : ∀ g : I → ℕ × ℕ, (∀ i,R (g i).1 (g i).2) →
      (∀ i,i≠j₀ → (g j₀).1<(g i).1) → holds F N g=0) :
    ∃ Q,Curve (n+2) Q ∧ ∀ x y,R x y → (p j₀).1< x → Hit Q x y := by
  by_contra! e
  have rich (Q) (q : Curve (n+2) Q) :
      ∃ x y,(R x y ∧ (p j₀).1< x) ∧ ¬Hit Q x y := by
    obtain ⟨x,y,a,b,c⟩ := e Q q
    exact ⟨x,y,⟨a,b⟩,c⟩
  obtain ⟨g,a,u,v⟩ := change_slots (R:=fun x y => R x y ∧ (p j₀).1< x)
    h z rich (univ.erase j₀) (notMem_erase j₀ _)
  apply a
  apply all
  · intro i
    by_cases l : i=j₀
    · rwa [l,u]
    exact (v i (mem_erase.mpr ⟨l,mem_univ _⟩)).1
  intro i l
  rw [u]
  exact (v i (mem_erase.mpr ⟨l,mem_univ _⟩)).2

theorem grid_all (F : Law I) (np : F≠0) (j₀ : I) :
    ∃ n L : ℕ, ∀ N> L, ∀ R : ℕ → ℕ → Prop,
      (∀ g : I → ℕ × ℕ, (∀ i,R (g i).1 (g i).2) →
        (∀ i,i≠j₀ → (g j₀).1<(g i).1) → holds F N g=0) →
      ∃ D : Finset Plane,D.card≤3 ∧ (∀ Y∈D, Curve n Y) ∧
        ∀ x y,R x y → ∃ Y∈D,Hit Y x y := by
  obtain ⟨n,h⟩ := width F
  obtain ⟨L,f⟩ := available F np
  refine ⟨n+2,L,?_⟩
  intro N l R all
  obtain ⟨p,w⟩ := f N l
  obtain ⟨Q,q,u⟩ := slice h w j₀
  by_cases b : ∃ x y,R x y ∧ ¬Hit Q x y
  · let a := Nat.find b
    obtain ⟨c,r,e⟩ := (show ∃ y,R a y ∧ ¬Hit Q a y from Nat.find_spec b)
    have z : holds F N (Function.update p j₀ (a,c))≠0 := fun k => e (u _ _ k)
    obtain ⟨Y,y,t⟩ := tail (R:=R) (j₀:=j₀) h z (by rw [Function.update_self];exact r) all
    rw [Function.update_self] at t
    obtain ⟨T,g,d⟩ := line a n
    refine ⟨{Q,T,Y},?_,?_,?_⟩
    · have h1 := card_insert_le Q {T,Y}
      have h2 := card_insert_le T {Y}
      rw [card_singleton] at h2
      omega
    · simp [q,y,g]
    intro i j m
    rcases lt_trichotomy i a with s|s|s
    · refine ⟨Q,by simp,?_⟩
      by_contra bad
      exact s.not_ge (Nat.find_min' b ⟨j,m,bad⟩)
    · exact ⟨T,by simp,s.symm ▸ d j⟩
    exact ⟨Y,by simp,t i j m s⟩
  refine ⟨{Q},by simp,by simp [q],fun i j m => ⟨Q,by simp,?_⟩⟩
  by_contra bad
  exact b ⟨i,j,m,bad⟩

#print axioms change_slots
#print axioms tail
#print axioms grid_all
end
end SigmaSkipCurve

/-! A subpower family of curves covers the entire set of solutions, including repeated bases. -/

namespace SigmaSkipCurve
noncomputable section
open scoped Classical
open SigmaRank SigmaParallelGaps SigmaGridCurve SigmaSplitModuli
open SigmaArms (Plane side shift spread bin width_bin)
open Finset

variable {k N M u v r b t B i j : ℕ}

theorem cover (t : ℕ) (h : 0< t) : ∃ n : ℕ,
    ∀ᶠ N : ℕ in Filter.atTop, ∀ u v,
      ∃ D : Finset Plane,D.card^t≤ N ∧ (∀ Y∈D, Curve n Y) ∧
        ∀ r b,Pair N u v r b → ∃ Y∈D, Hit Y r b := by
  let k := 24*t
  obtain ⟨P,hP,M,w⟩ := SigmaSplitModuli.uniform (@ptr (Fin (k+1))) shift
  obtain ⟨F,hF,g⟩ := integral P hP
  obtain ⟨n,L,G⟩ := grid_all F hF (0 : Fin (k+1))
  refine ⟨n,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (L+1),Filter.eventually_ge_atTop (M+1),
    Filter.eventually_ge_atTop (24^(2*t))] with N l m e
  intro u v
  obtain ⟨B,exp,d⟩ := balance h e
  have each (j : ℕ) : ∃ D : Finset Plane,D.card≤3 ∧ (∀ Y∈D, Curve n Y) ∧
      ∀ r b, Pair N u v r b ∧ band N B r=j → ∃ Y∈D, Hit Y r b := by
    apply G N (by omega) (fun r b => Pair N u v r b ∧ band N B r=j)
    intro f a s
    have q := test (x:=fun i => (f i).1) (a:=fun i => (f i).2) (fun i => (a i).1)
      s exp (fun i _ => band_eq (a i).1 ((a 0).2.trans (a i).2.symm))
    have v := w N (by omega) _ _ _ _ q
    unfold holds SigmaGridCurve.test
    apply g
    simp only [Int.cast_natCast]
    exact v
  choose D f a s using each
  refine ⟨(range (B^2+1)).biUnion D,?_,?_,?_⟩
  · have e := card_biUnion_le_card_mul (range (B^2+1)) D 3 (fun j _ => f j)
    rw [card_range] at e
    exact (Nat.pow_le_pow_left e t).trans d
  · intro Y q
    obtain ⟨i,_,p⟩ := mem_biUnion.mp q
    exact a i Y p
  intro r b q
  have z : band N B r< B^2+1 := Nat.lt_succ_of_le (min_le_left _ _)
  obtain ⟨Y,y,t⟩ := s (band N B r) r b ⟨q,rfl⟩
  exact ⟨Y,mem_biUnion.mpr ⟨_,mem_range.mpr z,y⟩,t⟩

#print axioms cover
end
end SigmaSkipCurve
