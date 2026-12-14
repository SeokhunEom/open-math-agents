import SigmaGridCurveAll
import SigmaObserverAll

/-! Organize each sample as two successive rows. The common prime can occupy either initial coordinate. -/

namespace SigmaArms
noncomputable section
open scoped Classical
open SigmaRank SigmaParallelGaps SigmaGridCurve SigmaTwoDirections
open SigmaFork (Packet Equation substitute)
open SigmaObserver

variable {k N B p t r a b c z : ℕ} {dir : Bool} {J T : Type}

def X (dir : Bool) (p t : ℕ) := if dir then t else p
def A (dir : Bool) (p t : ℕ) := if dir then p else t
structure Arm (dir : Bool) (N p t y b z c : ℕ) : Prop where
  first : Row dir true N (X dir p t) (A dir p t) y b
  second : Row dir false N y b z c

lemma bounds {y : ℕ} (h : Arm dir N p t y b z c) :
    0< p ∧ 0< t ∧ p≤ N^5 ∧ t≤ N^5 := by
  have w := h.first.toRow.toCell
  have h1 := w.px.pos
  have h2 := w.pa.pos
  have h3 := (Nat.le_mul_of_pos_right _ (pow_pos h1 2)).trans w.cap
  have h4 := (Nat.le_self_pow (by decide : 2≠0) _).trans
    ((Nat.le_mul_of_pos_left _ h2).trans w.cap)
  cases dir
  · exact ⟨h1,h2,h4,h3⟩
  · exact ⟨h2,h1,h3,h4⟩

def side (u v : J → T) (i : Slot J) := Sum.elim u v (ofLex i)
def tag : Slot J → Bool := side (fun _ => true) (fun _ => false)
def prev : Slot J → Slot J := side left left
def sel : Slot J → Slot J ⊕ Slot J :=
  side (fun j => .inl (right j)) (fun j => .inr (right j))
def shift : Slot (Fin (k+1)) → Option (Slot (Fin (k+1))) :=
  side (fun j => if j=0 then none else some (left 0)) (fun _ => none)

lemma before (k : ℕ) : Before (@shift k) := by
  intro l j h
  obtain ⟨t,rfl⟩ := (toLex : Fin (k+1) ⊕ Fin (k+1) ≃ _).surjective l
  rcases t with t|t
  · change (if t=0 then none else some (left 0))=some j at h
    split at h
    · contradiction
    rename_i ne
    rw [←Option.some.inj h]
    exact Sum.Lex.inl_lt_inl_iff.mpr (Fin.pos_of_ne_zero ne)
  change none=some j at h
  contradiction

def pack [Fintype J] (dir : Bool) (p : ℕ) (t y b z c : J → ℕ) : Packet (Slot J) :=
  ⟨p,p*∏ i,t i,side (X dir p ∘ t) y,side (A dir p ∘ t) b,side y z,side b c⟩

lemma view_pack [Fintype J] (dir : Bool) (p : ℕ) (t y b z c : J → ℕ) :
    view sel (pack dir p t y b z c)=fill p (fun i => (y i,b i)) := by
  funext j
  rcases j with _|l
  · rfl
  obtain ⟨u,rfl⟩ := (toLex : J ⊕ J ≃ Slot J).surjective l
  cases u <;> rfl

#print axioms bounds
#print axioms before
#print axioms view_pack
end
end SigmaArms

/-! Read the free coordinate and check adjacency between the two rows of each sample. -/

namespace SigmaArms
noncomputable section
open scoped Classical
open SigmaRank SigmaParallelGaps SigmaGridCurve SigmaTwoDirections
open SigmaFork (Packet Equation substitute)
open SigmaObserver

variable {k N B p : ℕ} {dir : Bool} {J : Type} [Fintype J] [LinearOrder J]
variable {t y b z c : J → ℕ}

omit [LinearOrder J] in
lemma left_read (dir : Bool) (p : ℕ) (t y b z c : J → ℕ) (i : J) :
    read dir tag (pack dir p t y b z c) (some (left i))=t i := by cases dir <;> rfl

omit [LinearOrder J] in
lemma right_read (dir : Bool) (p : ℕ) (t y b z c : J → ℕ) (i : J) :
    read dir tag (pack dir p t y b z c) (some (right i))=y i := by cases dir <;> rfl

lemma tree (h : ∀ i, Arm dir N p (t i) (y i) (b i) (z i) (c i)) :
    let v := pack dir p t y b z c
    Tree dir tag prev p v.x v.a ∧
      (∀ i, Row dir (tag i) N (v.x i) (v.a i) (v.y i) (v.b i)) ∧
      (∀ i, tag i=true → value dir (tag i) (v.x i) (v.a i)∣v.cost) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := (toLex : J ⊕ J ≃ Slot J).surjective j
    rcases i with i|i
    · cases dir <;> rfl
    exact ⟨Sum.Lex.inl_lt_inr i i,(h i).first.eq⟩
  · intro j
    obtain ⟨i,rfl⟩ := (toLex : J ⊕ J ≃ Slot J).surjective j
    rcases i with i|i
    · exact (h i).first
    exact (h i).second
  intro j hj
  obtain ⟨i,rfl⟩ := (toLex : J ⊕ J ≃ Slot J).surjective j
  rcases i with i|i
  · change read dir tag (pack dir p t y b z c) (some (left i)) ∣ p*∏ i,t i
    rw [left_read]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) _
  change false=true at hj
  contradiction

#print axioms left_read
#print axioms right_read
#print axioms tree
end
end SigmaArms

/-! Charge the first coordinate once and each later coordinate only its distance from the first. -/

namespace SigmaArms
noncomputable section
open scoped Classical
open SigmaRank SigmaParallelGaps SigmaGridCurve SigmaTwoDirections
open SigmaFork (Packet Equation substitute)
open SigmaObserver

variable {k N B p : ℕ} {dir : Bool}
variable {t y b z c : Fin (k+1) → ℕ}

lemma increasing (h : ∀ i, Arm dir N p (t i) (y i) (b i) (z i) (c i))
    (l : ∀ j, j≠0 → t 0< t j) :
    Increasing shift (read dir tag (pack dir p t y b z c)) := by
  intro j
  obtain ⟨i,rfl⟩ := (toLex : Fin (k+1) ⊕ Fin (k+1) ≃ _).surjective j
  rcases i with i|i
  · let w := read dir tag (pack dir p t y b z c)
    change (if i=0 then none else some (left (0 : Fin (k+1)))).elim 0
        (fun j => w (some j)) < read dir tag (pack dir p t y b z c) (some (left i))
    rw [left_read]
    by_cases e : i=0
    · rw [ite_eq_left e]
      exact (bounds (h i)).2.1
    rw [ite_eq_right e]
    change w (some (left 0)) < t i
    exact (left_read ..).trans_lt (l i e)
  change 0 < read dir tag (pack dir p t y b z c) (some (right i))
  rw [right_read]
  exact (h i).first.py.pos

def spread (t : Fin (k+1) → ℕ) := t 0 * ∏ j : Fin k, (t j.succ - t 0)

lemma prices (dir : Bool) (p : ℕ) (t y b z c : Fin (k+1) → ℕ) :
    let w := read dir tag (pack dir p t y b z c)
    mass w=(∏ i,t i)*(∏ i,y i) ∧
      mass (gaps shift w)=spread t*(∏ i,y i) ∧
      (∏ i,(pack dir p t y b z c).y i)=∏ i,y i*z i := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold mass
    rw [product]
    simp only [left_read,right_read]
  · unfold mass
    rw [product,Fin.prod_univ_succ]
    congr 1
    · unfold spread
      congr 1
      · exact left_read ..
      apply Finset.prod_congr rfl
      intro j _
      change read _ _ _ (some (left j.succ)) -
        (if j.succ=0 then none else some (left (0 : Fin (k+1)))).elim 0
          (fun l => read dir tag (pack dir p t y b z c) (some l))=_
      rw [left_read,ite_eq_right (Fin.succ_ne_zero _)]
      exact congrArg (fun m => t j.succ - m) (left_read ..)
    apply Finset.prod_congr rfl
    intro i _
    exact right_read ..
  rw [product,Finset.prod_mul_distrib]
  rfl

#print axioms increasing
#print axioms prices
end
end SigmaArms

/-! Convert the interval condition into the exact multiplicative margin in the rank estimate. -/

namespace SigmaArms
noncomputable section
open scoped Classical
open SigmaRank SigmaParallelGaps SigmaGridCurve SigmaTwoDirections
open SigmaFork (Packet Equation substitute)
open SigmaObserver

variable {k N B p : ℕ} {dir : Bool}
variable {t y b z c : Fin (k+1) → ℕ}

lemma budget (h : ∀ i, Arm dir N p (t i) (y i) (b i) (z i) (c i))
    (cost : N^11≤ B^k)
    (short : ∀ i, i≠0 → B*(t i-t 0)≤ y i*z i) :
    N*p*spread t ≤ ∏ i,y i*z i := by
  have hp := (bounds (h 0)).2.2
  have main : N*p*t 0 ≤ B^k := by
    calc
      _ ≤ N*N^5*N^5 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp.1) hp.2
      _ = N^11 := by ring
      _ ≤ _ := cost
  have g : B^k*(∏ j : Fin k, (t j.succ - t 0)) ≤ ∏ j : Fin k,y j.succ*z j.succ := by
    have l := Finset.prod_le_prod (s := Finset.univ)
      (fun j (_ : j∈Finset.univ) => short (Fin.succ j) (Fin.succ_ne_zero j))
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at l
    exact l
  rw [spread,←mul_assoc,Fin.prod_univ_succ (fun i => y i*z i)]
  exact (Nat.mul_le_mul_right _ main).trans (g.trans
    (Nat.le_mul_of_pos_left _ (mul_pos (h 0).first.py.pos (h 0).second.py.pos)))

theorem valid (h : ∀ i, Arm dir N p (t i) (y i) (b i) (z i) (c i))
    (l : ∀ j, j≠0 → t 0< t j)
    (cost : N^11≤ B^k)
    (short : ∀ i, i≠0 → B*(t i-t 0)≤ y i*z i) :
    Valid dir tag prev shift N (pack dir p t y b z c) := by
  have hp := bounds (h 0)
  have v := tree h
  refine ⟨(h 0).first.level,hp.1,hp.2.2.1,?_,dvd_mul_right _ _,v.2.2,v.1,v.2.1,
    before k,increasing h l,?_⟩
  · exact mul_pos hp.1 (Finset.prod_pos fun i _ => (bounds (h i)).2.1)
  obtain ⟨h1,h2,h3⟩ := prices dir p t y b z c
  rw [h1,h2,h3]
  change N*(p*(∏ i,t i)*(spread t*∏ i,y i)) ≤ _
  calc
    _ = (N*p*spread t)*((∏ i,t i)*∏ i,y i) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (budget h cost short)

#print axioms budget
#print axioms valid
end
end SigmaArms

/-! A whole short interval with one common prime maps to three proper moving curves. All constants are independent of the sample cardinality. -/

namespace SigmaArms
noncomputable section
open scoped Classical
open SigmaRank SigmaParallelGaps SigmaGridCurve SigmaTwoDirections
open SigmaFork (Packet Equation substitute)
open SigmaObserver

variable {k N B p : ℕ} {dir : Bool}
abbrev Plane := Polynomial (Polynomial ℤ)

theorem cover (dir : Bool) (k : ℕ) :
    ∃ n L : ℕ, ∀ N> L, ∀ p> N, ∀ B : ℕ, N^11≤ B^k →
      ∀ (S : Finset ℕ) (y b z c : ℕ → ℕ),
      (∀ i∈S, Arm dir N p i (y i) (b i) (z i) (c i)) →
      (∀ i∈S, ∀ j∈S, i< j → B*(j-i)≤ y j*z j) →
      ∃ D : Finset Plane, D.card≤3 ∧ (∀ Y∈D, Curve n Y) ∧
        ∀ i∈S, ∃ Y∈D, Hit Y (y i) (b i) := by
  obtain ⟨P,hP,M,w⟩ := SigmaObserver.uniform (@sel (Fin (k+1))) dir tag prev shift
  obtain ⟨F,hF,g⟩ := integral P hP
  obtain ⟨n,L,G⟩ := grid F hF (0 : Fin (k+1))
  refine ⟨n,max M L,?_⟩
  intro N hN p hp B d S y b z c a r
  apply G p (by omega) S y b
  intro t s l
  have v := valid (dir:=dir) (p:=p) (t:=t) (y:=y ∘ t) (b:=b ∘ t) (z:=z ∘ t) (c:=c ∘ t)
    (fun i => a (t i) (s i)) l d (fun i e => r _ (s 0) _ (s i) (l i e))
  have u := w N (by omega) _ v
  rw [view_pack] at u
  unfold holds test
  apply g
  simp only [Int.cast_natCast]
  exact u

#print axioms cover
end
end SigmaArms

/-! Group the varying inputs into B intervals and combine the corresponding curve lists. -/

namespace SigmaArms
noncomputable section
open scoped Classical
open SigmaRank SigmaParallelGaps SigmaGridCurve SigmaTwoDirections
open SigmaFork (Packet Equation substitute)
open SigmaObserver
open Finset

variable {k N B p M s i j : ℕ} {dir : Bool}

def bin (M s B i : ℕ) := B*(i-s)/(M+1)

lemma width_bin (l : s≤ j) (h : bin M s B i=bin M s B j) : B*(i-j) ≤ M := by
  unfold bin at h
  have v := Nat.lt_mul_div_succ (B*(i-s)) (Nat.succ_pos M)
  rw [Nat.succ_eq_add_one,h,mul_add,mul_one] at v
  have w := Nat.mul_div_le (B*(j-s)) (M+1)
  rw [show i-j=i-s-(j-s) by omega,Nat.mul_sub]
  omega

theorem strips (dir : Bool) (k : ℕ) :
    ∃ n L : ℕ, ∀ N> L, ∀ p> N, ∀ B : ℕ, 0< B → N^11≤ B^k →
      ∀ s M (S : Finset ℕ) (y b z c : ℕ → ℕ),
      (∀ i∈S, Arm dir N p i (y i) (b i) (z i) (c i)) →
      (∀ i∈S, s≤ i ∧ i≤ s+M ∧ M≤ y i*z i) →
      ∃ D : Finset Plane, D.card≤ B*3 ∧ (∀ Y∈D, Curve n Y) ∧
        ∀ i∈S, ∃ Y∈D, Hit Y (y i) (b i) := by
  obtain ⟨n,L,f⟩ := cover dir k
  refine ⟨n,L,?_⟩
  intro N hN p hp B hB e s M S y b z c a t
  let T (l : ℕ) := S.filter (fun i => bin M s B i=l)
  have each (l : ℕ) : ∃ D : Finset Plane, D.card≤3 ∧ (∀ Y∈D, Curve n Y) ∧
      ∀ i∈T l, ∃ Y∈D, Hit Y (y i) (b i) := by
    apply f N hN p hp B e (T l) y b z c (fun i w => a i (mem_filter.mp w).1)
    intro i hi j hj _
    obtain ⟨li,di⟩ := mem_filter.mp hi
    obtain ⟨lj,dj⟩ := mem_filter.mp hj
    exact (width_bin (t _ li).1 (dj.trans di.symm)).trans (t _ lj).2.2
  choose D d u w using each
  refine ⟨(range B).biUnion D,?_,?_,?_⟩
  · simpa only [card_range] using card_biUnion_le_card_mul (range B) D 3 (fun l _ => d l)
  · intro Y m
    obtain ⟨l,_,g⟩ := mem_biUnion.mp m
    exact u l Y g
  intro i r
  have q : bin M s B i < B := by
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos M)).mpr
    have := (t _ r).2.1
    exact Nat.mul_lt_mul_of_pos_left (by omega) hB
  obtain ⟨Y,l,h⟩ := w (bin M s B i) i (mem_filter.mpr ⟨r,rfl⟩)
  exact ⟨Y,mem_biUnion.mpr ⟨_,mem_range.mpr q,l⟩,h⟩

#print axioms width_bin
#print axioms strips
end
end SigmaArms

/-! Index the samples by arbitrary times, using injectivity only on the selected times. -/

namespace SigmaArms
noncomputable section
open scoped Classical
open SigmaRank SigmaParallelGaps SigmaGridCurve SigmaTwoDirections
open SigmaFork (Packet Equation substitute)
open SigmaObserver
open Finset

variable {k N B p M s i j : ℕ} {dir : Bool}

theorem indexed (dir : Bool) (k : ℕ) :
    ∃ n L : ℕ, ∀ N> L, ∀ p> N, ∀ B : ℕ, 0< B → N^11≤ B^k →
      ∀ s M (S : Finset ℕ) (t y b z c : ℕ → ℕ), Set.InjOn t S →
      (∀ i∈S, Arm dir N p (t i) (y i) (b i) (z i) (c i)) →
      (∀ i∈S, s≤ t i ∧ t i≤ s+M ∧ M≤ y i*z i) →
      ∃ D : Finset Plane, D.card≤ B*3 ∧ (∀ Y∈D, Curve n Y) ∧
        ∀ i∈S, ∃ Y∈D, Hit Y (y i) (b i) := by
  obtain ⟨n,L,f⟩ := strips dir k
  refine ⟨n,L,?_⟩
  intro N hN p hp B hB e s M S t y b z c inj a g
  let u := Function.invFunOn t (S : Set ℕ)
  have l (i : ℕ) (hi : i∈S) : u (t i)=i := inj.leftInvOn_invFunOn hi
  have r := f N hN p hp B hB e s M (S.image t) (y ∘ u) (b ∘ u) (z ∘ u) (c ∘ u)
    (by
      intro i hi
      obtain ⟨j,m,rfl⟩ := mem_image.mp hi
      simp only [Function.comp_apply,l j m]
      exact a j m)
    (by
      intro i hi
      obtain ⟨j,m,rfl⟩ := mem_image.mp hi
      simp only [Function.comp_apply,l j m]
      exact g j m)
  obtain ⟨D,d,v,w⟩ := r
  refine ⟨D,d,v,fun i hi => ?_⟩
  simpa only [Function.comp_apply,l i hi] using w (t i) (mem_image_of_mem t hi)

#print axioms indexed
end
end SigmaArms
