import SigmaSkewAll

/-! For a rational stationary point, the square of its primitive cyclotomic norm divides nine times the horizontal component of the direction. -/

namespace SigmaDrift
noncomputable section
open Finset
open scoped Classical
open SigmaSkew
open SigmaThreeMin (Step Row)

variable {N M L H B d h b a q r s c t j i : ℕ} {m z w e : ℚ}
variable {g : SigmaSkew.Frame} {p : Pair}

open SigmaRatio
variable {x y u v : ℤ}

lemma norm_div (cp : IsCoprime x y) (h : v*normF x y ^ 2= -lin x y*y^3*u) :
    normF x y ^ 2 ∣ 9*u := by
  let D := normF x y
  let A := lin x y
  have k : IsCoprime (D^2) y := (primitive cp).2.pow_left
  have j : D^2 ∣ A*u := by
    apply (k.pow_right (n:=3)).dvd_of_dvd_mul_left
    refine ⟨-v,?_⟩
    unfold D A
    linear_combination h
  obtain ⟨i,p⟩ := j
  apply (k.pow_right (n:=4)).dvd_of_dvd_mul_left
  refine ⟨16*u+i*A*(A^2-8*D),?_⟩
  have l : 3*y^2=4*D-A^2 := by unfold A D;linear_combination disc x y
  linear_combination (3*y^2+4*D-A^2)*u*l+A*(A^2-8*D)*p

lemma norm_big (hy : 0< y) (x : ℤ) : y ≤ 2*normF x y ∧ |x| ≤ 2*normF x y := by
  unfold normF
  have q : y ≤ y^2 := by nlinarith
  have p : |x| ≤ x^2 := by
    rw [←sq_abs]
    have z := abs_nonneg x
    have e : (|x|:ℤ)=0 ∨ (1:ℤ)≤|x| := by omega
    rcases e with h|h <;> nlinarith
  constructor <;> nlinarith [sq_nonneg (x+y)]

#print axioms norm_div
#print axioms norm_big
end
end SigmaDrift

/-! At the repeated root the two input coordinates have denominators dividing the root base denominator and its primitive norm, respectively. -/

namespace SigmaDrift
noncomputable section
open Finset
open scoped Classical
open SigmaSkew
open SigmaThreeMin (Step Row)

variable {N M L H B d h b a q r s c t j i : ℕ} {m z w e : ℚ}
variable {g : SigmaSkew.Frame} {p : Pair}

open SigmaRatio
open SigmaFlat (RowAt at_root)

def crit (g : SigmaSkew.Frame) (w : ℚ) := (g.Q:ℚ)+g.U*w
def aux (g : SigmaSkew.Frame) (w : ℚ) := (g.H:ℚ)+g.V*w+1

lemma vanish (d : Double g w) :
    aux g w*SigmaFlat.norm (crit g w)=1 ∧ (g.V:ℚ)*SigmaFlat.norm (crit g w)^2= -(2*crit g w+1)*g.U := by
  have u : (1:ℚ)^2=1 := by norm_num
  have z : base w 1 w=0 := by
    unfold base
    rw [mul_comm (w.den:ℚ),Rat.mul_den_eq_num]
    ring
  have v : ∀ k : ℚ, RowAt (crit g w) 0 (aux g w-1) (other g w w)
      g.U (branch w 1) g.V (out g w 1*branch w 1) k := by
    intro k
    have a := formula d u (w+k)
    obtain ⟨x,y⟩ := translate g w u w k
    rw [x,y,z] at a
    unfold RowAt aux crit
    convert a using 1
    ring_nf
  simpa only [sub_add_cancel] using at_root v

lemma cleared (d : Double g w) {x y : ℤ} (h : (y:ℚ)*crit g w=x) :
    (normF x y:ℚ)*aux g w=y^2 ∧ g.V*normF x y^2= -lin x y*y^3*g.U := by
  have m : (normF x y:ℚ)=(y:ℚ)^2*SigmaFlat.norm (crit g w) := by
    unfold normF SigmaFlat.norm
    push_cast
    rw [←h]
    ring
  have n : (lin x y:ℚ)=(y:ℚ)*(2*crit g w+1) := by
    unfold lin
    push_cast
    rw [←h]
    ring
  obtain ⟨s,r⟩ := vanish d
  constructor
  · rw [m]
    linear_combination (y:ℚ)^2*s
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [m,n]
  linear_combination (y:ℚ)^4*r

#print axioms vanish
#print axioms cleared
end
end SigmaDrift

/-! The primitive slope recovers the root parameter by an integral linear combination of the two coordinate displacements. -/

namespace SigmaDrift
noncomputable section
open Finset
open scoped Classical
open SigmaSkew
open SigmaThreeMin (Step Row)

variable {N M L H B d h b a q r s c t j i : ℕ} {m z w e : ℚ}
variable {g : SigmaSkew.Frame} {p : Pair}
variable {x y D u v : ℤ}

open SigmaRatio

lemma den_clear (e : ∃ k : ℤ, w*(D:ℚ)=k) : (w.den:ℤ) ∣ D := by
  obtain ⟨k,h⟩ := e
  apply w.isCoprime_num_den.symm.dvd_of_dvd_mul_left
  refine ⟨k,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [←Rat.mul_den_eq_num,←h]
  ring

lemma den_bound (h : (y:ℚ)*crit g w=x) (l : (D:ℚ)*aux g w=y^2) :
    (w.den:ℤ) ∣ y*D := by
  obtain ⟨i,j,r⟩ := g.primitive
  apply den_clear
  refine ⟨i*y*(y^2-D*(g.H+1))+j*D*(x-y*g.Q),?_⟩
  have e : (i:ℚ)*g.V+j*g.U=1 := by exact_mod_cast r
  unfold crit at h
  unfold aux at l
  push_cast
  linear_combination (i:ℚ)*y*l+(j:ℚ)*D*h-w*y*D*e

lemma sizes (d : Double g w) (h : (y:ℚ)*crit g w=x) (cp : IsCoprime x y) (hy : 0< y) :
    (w.den:ℤ) ≤ y*normF x y ∧ normF x y ^ 2 ≤ 9*g.U := by
  obtain ⟨l,j⟩ := cleared d h
  have p := g.pos
  exact ⟨Int.le_of_dvd (mul_pos hy (SigmaRatio.positive hy _)) (den_bound h l),
     Int.le_of_dvd (by positivity) (norm_div cp j)⟩

#print axioms den_clear
#print axioms den_bound
#print axioms sizes
end
end SigmaDrift

/-! In the repeated-root case the absolute value of the primitive linear factor is at most thirty-six times the input base. This controls a possible increase at a singular row. -/

namespace SigmaDrift
noncomputable section
open Finset
open scoped Classical
open SigmaSkew
open SigmaThreeMin (Step Row)

variable {N M L H B d h b a q r s c t j i : ℕ} {m z w e : ℚ}
variable {g : SigmaSkew.Frame} {p : Pair}
variable {x y D u v : ℤ}

open SigmaRatio

lemma bound_linear (d : Double g w) (f : Fits g t (q,a)) (qp : 0< q) :
    |line w t| ≤ 36*(q:ℤ) := by
  let X := crit g w
  let x : ℤ := X.num
  let y : ℤ := X.den
  let D := normF x y
  have yp : 0 < y := by unfold y;exact_mod_cast X.den_pos
  have r : (y:ℚ)*crit g w=x := by
    change ((X.den:ℤ):ℚ)*X=X.num
    rw [Int.cast_natCast,mul_comm,Rat.mul_den_eq_num]
  have cp : IsCoprime x y := X.isCoprime_num_den
  obtain ⟨v,h⟩ := sizes d r cp yp
  have dp : 0< D := SigmaRatio.positive yp _
  have k : y*g.U*line w t=(w.den:ℤ)*(y*q-x) := by
    have m : (q:ℚ)=(g.Q:ℚ)+g.U*t := by unfold SigmaSkew.Frame.U;exact_mod_cast f.1
    apply Int.cast_injective (α:=ℚ)
    unfold line
    unfold crit at r
    push_cast
    rw [m,←r,←Rat.mul_den_eq_num]
    ring
  have up := g.pos
  have wp : (0:ℤ)< w.den := by exact_mod_cast w.den_pos
  obtain ⟨h1,h2⟩ := norm_big yp x
  have p : 1 ≤ (q:ℤ) := by omega
  have b : |y*q-x| ≤ 4*D*q := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos yp,abs_of_pos (by omega : (0:ℤ)< q)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (by omega : (0:ℤ)≤ q),mul_le_mul_of_nonneg_left p dp.le]
  apply le_of_mul_le_mul_left _ (mul_pos yp up)
  calc
    y*g.U*|line w t|=|y*g.U*line w t| := by rw [abs_mul,abs_of_pos (mul_pos yp up)]
    _ = (w.den:ℤ)*|y*q-x| := by rw [k,abs_mul,abs_of_pos wp]
    _ ≤ y*D*(4*D*q) := mul_le_mul v b (abs_nonneg _) (mul_pos yp dp).le
    _ = 4*y*q*D^2 := by ring
    _ ≤ 4*y*q*(9*g.U) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = y*g.U*(36*q) := by ring

lemma singular_bound (d : Double g w) (f : Fits g t (q,a)) (p : Step N q a r b)
    (j : Pt w 1 t r ∨ Pt w (-1) t r) : r ≤ 36*q := by
  have k := bound_linear d f p.src.qp.pos
  have u : (r:ℤ)=line w t ∨ (r:ℤ)= -line w t := by
    unfold line
    unfold Pt at j
    rcases j with j|j
    · rw [one_mul] at j
      exact Or.inl (by exact_mod_cast j)
    rw [neg_one_mul] at j
    exact Or.inr (by exact_mod_cast j)
  rw [abs_le] at k
  omega

#print axioms bound_linear
#print axioms singular_bound
end
end SigmaDrift

/-! When two prescribed lines do not agree with the deformation, they can intersect in at most one point for each sign branch. Treat a growth violation the same way. -/

namespace SigmaDrift
noncomputable section
open Finset
open scoped Classical
open SigmaSkew
open SigmaThreeMin (Step Row)

variable {N M L H B d h b a q r s c t j i : ℕ} {m z w e : ℚ}
variable {g : SigmaSkew.Frame} {p : Pair}
variable {x y D u v : ℤ}
variable {l k : ℚ}

def Against (m l k : ℚ) (p y : Pair) :=
  On l k y ∧ ¬(y.1 ≤ 36*p.1 ∧ Motion m l p y)

lemma pinpoint (f : On m z p) (s : On l k p) (n : m≠l) {p' : Pair}
    (f' : On m z p') (s' : On l k p') : p.1=p'.1 := by
  apply Nat.cast_injective (R:=ℚ)
  apply mul_left_cancel₀ (sub_ne_zero.mpr n)
  unfold On at *
  linear_combination s-f+f'-s'

def Ray (N : ℕ) (g : SigmaSkew.Frame) (w e l k : ℚ) (t : ℕ) :=
  ∃ q a r b, Fits g t (q,a) ∧ Step N q a r b ∧
    Against g.m l k (q,a) (r,b) ∧ Pt w e t r

lemma one_ray (d : Double g w) (ne : e=1 ∨ e= -1)
    (u : Ray N g w e l k t) (v : Ray N g w e l k i) : t=i := by
  obtain ⟨q,a,r,b,f,s,⟨o,ng⟩,h⟩ := u
  obtain ⟨q',a',r',b',f',s',⟨o',_⟩,h'⟩ := v
  have sq : e^2=1 := by rcases ne with rfl|rfl <;> norm_num
  obtain ⟨j,m⟩ := SigmaSkew.trace d f s sq h
  have j' := (SigmaSkew.trace d f' s' sq h').1
  have n : out g w e≠l := by
    intro nn
    apply ng
    rw [nn] at m
    refine ⟨singular_bound d f s ?_,m⟩
    rcases ne with rfl|rfl
    · exact .inl h
    exact .inr h
  have y : r=r' := pinpoint j o n j' o'
  exact Pt.inj sq h (y.symm ▸ h')

lemma four (d : Double g w) (T : Finset ℕ)
    (a : ∀ t∈T, Sample N g (Against g.m l k) t) : T.card ≤ 4 := by
  let E (t : ℕ) := Pt w 1 t 1 ∨ Pt w (-1) t 1
  let P := Ray N g w 1 l k
  let U := T.filter (fun t => ¬E t)
  have x := unit_bound w (T.filter E) (fun _ v => (mem_filter.mp v).2)
  have y : (U.filter P).card ≤ 1 := by
    apply card_le_one.mpr
    exact fun _ i _ j => one_ray d (.inl rfl) (l:=l) (k:=k) (N:=N)
      (mem_filter.mp i).2 (mem_filter.mp j).2
  have z : (U.filter (fun t => ¬P t)).card ≤ 1 := by
    have v (t) (h : t∈U.filter (fun t => ¬P t)) : Ray N g w (-1) l k t := by
      obtain ⟨f,o⟩ := mem_filter.mp h
      obtain ⟨j,p⟩ := mem_filter.mp f
      obtain ⟨q,a,r,b,eq,s,m⟩ := a t j
      rcases choices d eq s with i|i|i|i
      · exact (p (.inl i)).elim
      · exact (p (.inr i)).elim
      · exact (o ⟨q,a,r,b,eq,s,m,i⟩).elim
      exact ⟨q,a,r,b,eq,s,m,i⟩
    exact card_le_one.mpr (fun _ i _ j => one_ray d (.inr rfl) (v _ i) (v _ j))
  have h1 : (T.filter E).card+U.card=T.card := card_filter_add_card_filter_not E
  have h2 := card_filter_add_card_filter_not P (s:=U)
  omega

#print axioms pinpoint
#print axioms one_ray
#print axioms four
end
end SigmaDrift

/-! In a base interval of length M below the next prime, exclude only a subpower number of samples before the affine motion and the growth estimate both hold. -/

namespace SigmaDrift
noncomputable section
open Finset
open scoped Classical
open SigmaSkew
open SigmaThreeMin (Step Row)

variable {N M L H B d h b a q r s c t j i : ℕ} {m z w e : ℚ}
variable {g : SigmaSkew.Frame} {p : Pair}
variable {x y D u v : ℤ}
variable {l k : ℚ}

lemma horizontal (v : g.m=0) (p : 0< g.H) : g.disc ≠ 0 := by
  have k : 0 < (g.H:ℤ) := by omega
  have r : g.disc= -((g.H:ℤ)+1)^3*(3*g.H-1) := by
    unfold SigmaSkew.Frame.disc delta SigmaSkew.Frame.lead SigmaSkew.Frame.quad
      SigmaSkew.Frame.lin SigmaSkew.Frame.cst SigmaSkew.Frame.V SigmaSkew.Frame.U
    rw [v]
    norm_num
    ring
  rw [r]
  apply mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (by omega)))
  omega

def Fail (N M : ℕ) (m z l k : ℚ) (p : Pair) :=
  On m z p ∧ ∃ r b, Step N p.1 p.2 r b ∧ M < r ∧ Against m l k p (r,b)

lemma short (hn : 0< N) (e : N≤ M) (a : 4^h ≤ M) (u : Local M h)
    (S : Finset Pair) (d : ∀ p∈S, i ≤ p.1 ∧ p.1 ≤ i+M ∧ Fail N M m z l k p) :
    S.card^h ≤ M := by
  by_cases sm : S.card ≤ 1
  · exact (Nat.pow_le_pow_left (show S.card≤4 by omega) h).trans a
  obtain ⟨x,j,w⟩ := S.exists_min_image Prod.fst (card_pos.mp (by omega))
  obtain ⟨b,_,o,_,_,c,_⟩ := d x j
  let g : SigmaSkew.Frame := ⟨x.1,x.2,m⟩
  have f : ∀ p∈S, ∃ t, Fits g t p := fun p k =>
    param (Q:=x.1) (H:=x.2) (q:=p.1) (a:=p.2) o (d p k).2.2.1 (w p k)
  choose! tt p using f
  have r : Set.InjOn tt ↑S := fun i a k b e => (p i a).unique (e.symm ▸ p k b)
  rw [←card_image_of_injOn r]
  by_cases v : g.disc=0
  · have q : g.m≠0 := fun z => horizontal (g:=g) z c.src.ap.pos v
    obtain ⟨w,y⟩ := split_of_zero (g.leading q) v
    refine (Nat.pow_le_pow_left (four (N:=N) (l:=l) (k:=k) y _ ?_) h).trans a
    intro t f
    obtain ⟨x,m,rfl⟩ := mem_image.mp f
    obtain ⟨_,_,_,r,b,s,_,h⟩ := d x m
    exact ⟨x.1,x.2,r,b,p x m,s,h⟩
  have z : Box M g := by
    obtain ⟨y,ys,yn⟩ := exists_mem_ne (lt_of_not_ge sm) x
    obtain ⟨_,_,_,_,_,s,_⟩ := d y ys
    obtain ⟨j,r,a,b⟩ := sizeG (g:=g) c.src s.src (p y ys) yn
    have k := Nat.pow_le_pow_left e 3
    exact ⟨j.trans k,r.trans k,a.trans k,b.trans k⟩
  apply u g z v 0
  intro t f
  obtain ⟨y,v,rfl⟩ := mem_image.mp f
  obtain ⟨_,l,_,r,b,s,k,_⟩ := d y v
  have e' : tt y ≤ M := by
    have a : y.1=x.1+m.den*tt y := (p y v).1
    have c := Nat.le_mul_of_pos_left (tt y) m.den_pos
    omega
  have i := (Nat.pow_le_pow_left e' 3).trans (Nat.pow_le_pow_right
    (show 0< M by omega) (show 3≤5 by decide))
  refine ⟨Nat.zero_le _,by omega,i,?_⟩
  rw [g.evaluate (p y v) s,Int.natAbs_natCast]
  have h := Nat.mul_pos s.dst.ap.pos (pow_pos s.dst.qp.pos 2)
  exact ⟨by positivity,r,s.dst.qp,k,dvd_mul_left _ _⟩

#print axioms horizontal
#print axioms short
end
end SigmaDrift

/-! At a fixed scale above the original lower bound, split the input bases into at most B cubed plus one windows. The resulting list is uniform in the two prescribed equations. -/

namespace SigmaDrift
noncomputable section
open Finset
open scoped Classical
open SigmaSkew
open SigmaThreeMin (Step Row)

variable {N M L H B d h b a q r s c t j i : ℕ} {m z w e : ℚ}
variable {g : SigmaSkew.Frame} {p : Pair}
variable {x y D u v : ℤ}
variable {l k : ℚ}

structure Scale (N B d : ℕ) : Prop where
  pos : 0< N
  dp : 0< d
  big : 36 ≤ B
  length : 2*d ≤ B
  enough : N ≤ B^d
  power : 4^d ≤ N
  sieve : ∀ M ≥ N, Local M d

def piece (N M B : ℕ) (m z l k : ℚ) : Finset Pair :=
  (range (N^2+1) ×ˢ range (N^3+1)).filter (fun p =>
    M ≤ N^2 ∧ p.1 ≤ B^3*M ∧ Fail N M m z l k p)

lemma piece_card (P : Scale N B d) (e : N≤ M) (m z l k : ℚ) :
    (piece N M B m z l k).card ≤ B^6 := by
  let S := piece N M B m z l k
  have pm : 0< M := P.pos.trans_le e
  have g (p : Pair) (s : p∈S) : M ≤ N^2 ∧ p.1 ≤ B^3*M ∧ Fail N M m z l k p :=
    (mem_filter.mp s).2
  rcases S.eq_empty_or_nonempty with r|⟨w,u⟩
  · change S.card ≤ _
    rw [r,card_empty]
    exact Nat.zero_le _
  have b : M ≤ (B^2)^d := by
    rw [←pow_mul,mul_comm 2,pow_mul]
    exact (g w u).1.trans (Nat.pow_le_pow_left P.enough _)
  have f (p : Pair) (j : p∈S) : p.1/M ∈ range (B^3+1) := by
    rw [mem_range,Nat.lt_succ_iff]
    apply Nat.le_of_mul_le_mul_right _ pm
    exact (Nat.div_mul_le_self ..).trans (g p j).2.1
  have v : S.card ≤ B^2*(range (B^3+1)).card := by
    apply card_le_mul_card_image_of_maps_to (f:=fun p => p.1/M) f
    intro j _
    apply (Nat.pow_le_pow_iff_left P.dp.ne').mp
    refine le_trans (short P.pos e (P.power.trans e) (P.sieve M e) (i:=j*M)
      (m:=m) (z:=z) (l:=l) (k:=k) _ ?_) b
    intro p h
    obtain ⟨a,r⟩ := mem_filter.mp h
    subst j
    have x := Nat.mod_add_div p.1 M
    rw [mul_comm] at x
    have i := Nat.mod_lt p.1 pm
    exact ⟨Nat.div_mul_le_self ..,by omega,(g p a).2.2⟩
  rw [card_range] at v
  have a := P.big
  have q : B^3+1 ≤ B^4 := by
    have r := Nat.one_le_pow 3 B (by omega)
    rw [show 4=3+1 by rfl,pow_succ B 3]
    exact le_trans (show B^3+1 ≤ B^3*2 by omega) (Nat.mul_le_mul_left _ (by omega))
  rw [show 6=2+4 by rfl,pow_add]
  exact v.trans (Nat.mul_le_mul_left _ q)

#print axioms piece_card
end
end SigmaDrift

/-! Combine the scales for the next prime. Every transition outside a small list either contracts by more than B squared or has a matching motion with growth at most 36. -/

namespace SigmaDrift
noncomputable section
open Finset
open scoped Classical
open SigmaSkew
open SigmaThreeMin (Step Row)

variable {N M L H B d h b a q r s c t j i : ℕ} {m z w e : ℚ}
variable {g : SigmaSkew.Frame} {p : Pair}
variable {x y D u v : ℤ}
variable {l k : ℚ}

def bill (N B d : ℕ) (m z l k : ℚ) :=
  (range d).biUnion (fun j => piece N (N*B^j) B m z l k)

lemma bill_card (P : Scale N B d) (m z l k : ℚ) :
    (bill N B d m z l k).card ≤ B^7 := by
  have b := P.big
  have w := P.length
  rw [show 7=1+6 by rfl,pow_add,pow_one]
  refine (card_biUnion_le_card_mul _ _ (B^6) ?_).trans
    (Nat.mul_le_mul_right _ (by rw [card_range];omega))
  intro j _
  exact piece_card P (Nat.le_mul_of_pos_right _ (by positivity)) m z l k

lemma level (P : Scale N B d) (v : N < r) (w : r ≤ N^2) :
    ∃ j< d, N*B^j < r ∧ r ≤ N*B^j*B := by
  have m : r ≤ N*B^d := w.trans (by rw [sq];exact Nat.mul_le_mul_left _ P.enough)
  suffices h : ∀ t : ℕ, r ≤ N*B^t → ∃ j< t, N*B^j < r ∧ r ≤ N*B^j*B from h d m
  intro t
  induction t with
  | zero =>
    rw [pow_zero,mul_one]
    exact fun e => False.elim (v.not_ge e)
  | succ t ih =>
    intro k
    by_cases l : r ≤ N*B^t
    · obtain ⟨j,b,u⟩ := ih l
      exact ⟨j,by omega,u⟩
    rw [pow_succ,←mul_assoc] at k
    exact ⟨t,by omega,by omega,k⟩

def Drift (B : ℕ) (m l : ℚ) (q a r b : ℕ) :=
  B^2*r < q ∨ r ≤ 36*q ∧ Motion m l (q,a) (r,b)

theorem off_list (P : Scale N B d) (e : Step N q a r b)
    (x : On m z (q,a)) (y : On l k (r,b)) (o : (q,a) ∉ bill N B d m z l k) :
    Drift B m l q a r b := by
  by_cases j : B^2*r < q
  · exact .inl j
  apply Or.inr
  by_contra h
  obtain ⟨i,p,s,t⟩ := level P e.dst.lq e.dst.base
  apply o
  apply mem_biUnion.mpr
  refine ⟨i,mem_range.mpr p,mem_filter.mpr ⟨?_,s.le.trans e.dst.base,?_,x,r,b,e,s,y,h⟩⟩
  · exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le e.src.base),
      mem_range.mpr (Nat.lt_succ_of_le e.src.other)⟩
  change q ≤ _
  exact (le_of_not_gt j).trans ((Nat.mul_le_mul_left _ t).trans (le_of_eq (by ring)))

#print axioms bill_card
#print axioms level
#print axioms off_list
end
end SigmaDrift

/-! Two compatible transitions off the list force a decrease by a factor strictly greater than B. Repeating the decrease would violate the lower bound on the final prime. -/

namespace SigmaDrift
noncomputable section
open Finset
open scoped Classical
open SigmaSkew
open SigmaThreeMin (Step Row)

variable {N M L H B d h b a q r s c t j i : ℕ} {m z w e : ℚ}
variable {g : SigmaSkew.Frame} {p : Pair}
variable {x y D u v : ℤ}
variable {l k : ℚ}

lemma fall (n : 2 ≤ N) (p : 36 ≤ B) (p₁ : Step N q a r b) (p₂ : Step N r b s c)
    (rt : ¬3∣r) (d : Drift B m l q a r b) (g : Drift B l z r b s c) :
    B*s < q := by
  have bp : 0 < B := by omega
  have k : B ≤ B^2 := Nat.le_self_pow (by decide) _
  rcases d with d|⟨x,y⟩ <;> rcases g with g|⟨v,w⟩
  · exact lt_trans ((Nat.mul_le_mul_right s k).trans_lt g)
      ((Nat.le_mul_of_pos_left _ (pow_pos bp 2)).trans_lt d)
  · refine lt_of_le_of_lt ?_ d
    have vr : s ≤ B*r := v.trans (Nat.mul_le_mul_right _ p)
    rw [sq, mul_assoc]
    exact Nat.mul_le_mul_left _ vr
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le B)
    rw [←mul_assoc,←sq]
    exact g.trans_le (x.trans (Nat.mul_le_mul_right _ p))
  exact (block (N:=N) n p₁ p₂ rt y w).elim

lemma too_far {q : ℕ → ℕ} (P : Scale N B d)
    (s : q 0 ≤ N^2) (t : N < q (2*d)) (x : ∀ i< d, B*q (2*i+2) < q (2*i)) :
    False := by
  have a : ∀ i≤ d, B^i*q (2*i) ≤ q 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro h
      rw [pow_succ,mul_assoc,show 2*(i+1)=2*i+2 by omega]
      exact (Nat.mul_le_mul_left _ (x i (by omega)).le).trans (ih (by omega))
  have e := Nat.mul_lt_mul_of_le_of_lt P.enough t (P.pos.trans_le P.enough)
  rw [←sq] at e
  exact e.not_ge ((a d le_rfl).trans s)

#print axioms fall
#print axioms too_far
end
end SigmaDrift

/-! The vertices of a directed graph are rational affine functions of the square base. For every edge prepare a small list depending only on that edge and the scale. Every long compatible walk hits the union. -/

namespace SigmaDrift
noncomputable section
open Finset
open scoped Classical
open SigmaSkew
open SigmaThreeMin (Step Row)

variable {N M L H B d h b a q r s c t j i : ℕ} {m z w e : ℚ}
variable {g : SigmaSkew.Frame} {p : Pair}
variable {x y D u v : ℤ}
variable {l k : ℚ}
variable {F : Finset ((ℚ × ℚ) × ℚ × ℚ)}

abbrev Graph := ℚ × ℚ
abbrev Edge := Graph × Graph

def exception (N B d : ℕ) (c : Edge) := bill N B d c.1.1 c.1.2 c.2.1 c.2.2

def Walk (F : Finset Edge) (L : ℕ) (q a : ℕ → ℕ) :=
  ∃ f : ℕ → Graph, (∀ i ≤ L, On (f i).1 (f i).2 (q i,a i)) ∧
    ∀ i< L, (f i,f (i+1)) ∈ F

def Run (N L : ℕ) (q a : ℕ → ℕ) :=
  ∀ i< L, Step N (q i) (a i) (q (i+1)) (a (i+1)) ∧ ¬3∣q (i+1)

lemma walk (P : Scale N B d) (n : 2 ≤ N) {q a : ℕ → ℕ}
    (u : Run N (2*d) q a) (w : Walk F (2*d) q a) :
    ∃ i<2*d, (q i,a i)∈F.biUnion (exception N B d) := by
  by_contra! o
  obtain ⟨f,y,z⟩ := w
  have dp := P.dp
  have r (i : ℕ) (v : i<2*d) :
      Drift B (f i).1 (f (i+1)).1 (q i) (a i) (q (i+1)) (a (i+1)) := by
    refine off_list P (u i v).1 (y i v.le) (y _ v) ?_
    exact fun e => o i v (mem_biUnion.mpr ⟨_,z i v,e⟩)
  have b := (u 0 (by omega)).1.src.base
  have t := (u (2*d-1) (by omega)).1.dst.lq
  rw [show 2*d-1+1=2*d by omega] at t
  apply too_far (q:=q) P b t
  intro i e
  exact fall n P.big (u (2*i) (by omega)).1 (u (2*i+1) (by omega)).1
    (u (2*i) (by omega)).2 (r _ (by omega)) (r _ (by omega))

lemma word (P : Scale N B d) (n : 2 ≤ N) (f : ℕ → Graph) :
    ∃ S : Finset Pair, S.card ≤ B^8 ∧ ∀ q a : ℕ → ℕ,
      Run N (2*d) q a → (∀ i ≤ 2*d, On (f i).1 (f i).2 (q i,a i)) →
      ∃ i<2*d, (q i,a i)∈S := by
  let U := (range (2*d)).image (fun i => (f i,f (i+1)))
  refine ⟨U.biUnion (exception N B d),?_,fun q a u g =>
    walk P n u ⟨f,g,fun i h => mem_image.mpr ⟨i,mem_range.mpr h,rfl⟩⟩⟩
  refine (card_biUnion_le_card_mul _ _ (B^7) (fun _ _ => bill_card P _ _ _ _)).trans ?_
  have c : U.card ≤ B := card_image_le.trans (by rw [card_range];exact P.length)
  rw [show 8=1+7 by rfl,pow_add,pow_one]
  exact Nat.mul_le_mul_right _ c

#print axioms walk
#print axioms word
end
end SigmaDrift

/-! Choose B as the integer root of order 8h. A word of length 32h in edges has an inverse list with cardinality to the power h at most N. -/

namespace SigmaDrift
noncomputable section
open Finset
open scoped Classical
open SigmaSkew
open SigmaThreeMin (Step Row)

variable {N M L H B d h b a q r s c t j i : ℕ} {m z w e : ℚ}
variable {g : SigmaSkew.Frame} {p : Pair}
variable {x y D u v : ℤ}
variable {l k : ℚ}
variable {F : Finset ((ℚ × ℚ) × ℚ × ℚ)}

lemma price (h : ℕ) (ph : 0< h) :
    ∃ L : ℕ, ∀ N ≥ L, 2≤ N ∧ ∃ B : ℕ, Scale N B (16*h) ∧ (B^8)^h ≤ N := by
  obtain ⟨K,k⟩ := window (16*h) (by omega)
  refine ⟨max (K+2) (max ((36+32*h)^(8*h)) (4^(16*h))),?_⟩
  intro N n
  obtain ⟨s,r⟩ := max_le_iff.mp n
  obtain ⟨u,v⟩ := max_le_iff.mp r
  let B := (8*h).nthRoot N
  have z : 0<8*h := by omega
  have b : 36+32*h ≤ B := (Nat.le_nthRoot_iff z.ne').mpr u
  refine ⟨by omega,B,⟨by omega,by omega,by omega,by omega,?_,v,
    fun M m => k M (by omega)⟩,?_⟩
  · have t : B+1 ≤ B^2 := by nlinarith
    rw [show 16*h=2*(8*h) by omega,pow_mul]
    exact (Nat.lt_pow_nthRoot_add_one z.ne' N).le.trans (Nat.pow_le_pow_left t _)
  rw [←pow_mul]
  exact Nat.pow_nthRoot_le (Or.inl z.ne')

theorem prescribed (h : ℕ) (ph : 0< h) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ f : ℕ → Graph, ∃ S : Finset Pair, S.card^h ≤ N ∧
      ∀ q a : ℕ → ℕ, Run N (32*h) q a →
      (∀ i ≤ 32*h, On (f i).1 (f i).2 (q i,a i)) →
      ∃ i<32*h, (q i,a i)∈S := by
  obtain ⟨L,l⟩ := price h ph
  refine ⟨L,?_⟩
  intro N n f
  obtain ⟨v,B,p,b⟩ := l N n
  obtain ⟨S,s,w⟩ := word p v f
  rw [show 32*h=2*(16*h) by omega]
  exact ⟨S,(Nat.pow_le_pow_left s _).trans b,w⟩

theorem directed (h : ℕ) (ph : 0< h) :
    ∃ L : ℕ, ∀ N ≥ L, ∃ charge : Edge → Finset Pair, (∀ e, (charge e).card^h ≤ N) ∧
      ∀ F : Finset Edge, ∀ q a : ℕ → ℕ,
        Run N (32*h) q a → Walk F (32*h) q a →
        ∃ i<32*h, (q i,a i)∈F.biUnion charge := by
  obtain ⟨L,l⟩ := price h ph
  refine ⟨L,?_⟩
  intro N n
  obtain ⟨v,B,p,b⟩ := l N n
  refine ⟨exception N B (16*h),?_,?_⟩
  · intro e
    have z := p.big
    exact (Nat.pow_le_pow_left ((bill_card p _ _ _ _).trans
      (Nat.pow_le_pow_right (by omega : 0< B) (by decide : 7≤8))) _).trans b
  rw [show 32*h=2*(16*h) by omega]
  exact fun _ _ _ => walk p v

#print axioms price
#print axioms prescribed
#print axioms directed
end
end SigmaDrift

/-! Starting from an exact pair, unique factorization recovers every later row. Use the constant functions given by their cofactors to encode a short walk. -/

namespace SigmaDrift
noncomputable section
open Finset
open scoped Classical
open SigmaSkew
open SigmaThreeMin (Step Row)

variable {N M L H B d h b a q r s c t j i : ℕ} {m z w e : ℚ}
variable {g : SigmaSkew.Frame} {p : Pair}
variable {x y D u v : ℤ}
variable {l k : ℚ}
variable {F : Finset ((ℚ × ℚ) × ℚ × ℚ)}

open SigmaSieve (Chain later definite)
open SigmaPairTarget (H1 union_bound)

def height (d : ℕ) := 32*(2*(d+1))
def GraphTarget : Prop :=
  ∃ L d T : ℕ, 0 < L ∧ ∀ N ≥ T, ∃ F : Finset Edge, F.card^(d+1) ≤ N^d ∧
    ∀ a q : ℕ → ℕ, Chain N L a q → ∃ i, i+height d ≤ L ∧
      Walk F (height d) (fun t => q (i+t)) (fun t => a (i+t))

def arrow (p : Pair) : Edge := ((0,p.1),(0,p.2))
def record (x : Pair) (t : ℕ) := ((later^[t] x).2,(later^[t+1] x).2)
def segment (L : ℕ) (x : Pair) := (range L).image (record x)

lemma orbit {a q : ℕ → ℕ} (c : Chain N L a q) (b : i+t ≤ L) :
    later^[t] (q i,a i)=(q (i+t),a (i+t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih (by omega),definite (c.edge (i:=i+t) (by omega))]
    rfl

lemma encode {a q : ℕ → ℕ} (c : Chain N L a q) (b : i+H ≤ L)
    {U : Finset Pair} (m : (q i,a i)∈U) :
    Walk ((U.biUnion (segment H)).image arrow) H (fun t => q (i+t)) (fun t => a (i+t)) := by
  refine ⟨fun t => (0,a (i+t)),fun _ _ => by simp [On],?_⟩
  intro t h
  refine mem_image.mpr ⟨record (q i,a i) t,mem_biUnion.mpr
    ⟨_,m,mem_image.mpr ⟨t,mem_range.mpr h,rfl⟩⟩,?_⟩
  unfold record
  rw [orbit c (i:=i) (t:=t) (by omega),orbit c (i:=i) (t:=t+1) (by omega)]
  rfl

lemma forward (e : H1) : GraphTarget := by
  obtain ⟨L,d,T,l,w⟩ := SigmaSieve.precise_iff.mp e
  let K := height (2*d+1)
  refine ⟨L+K,2*d+1,max T (K^(2*(d+1))),by omega,?_⟩
  intro N n
  obtain ⟨f,g⟩ := max_le_iff.mp n
  obtain ⟨U,u,x⟩ := w N f
  refine ⟨(U.biUnion (segment K)).image arrow,?_,?_⟩
  · refine (Nat.pow_le_pow_left card_image_le _).trans (union_bound (segment K) u ?_)
    intro y
    have b : (segment K y).card ≤ K := card_image_le.trans (by rw [card_range])
    exact (Nat.pow_le_pow_left b _).trans g
  intro a q r
  have p : Chain N L a q := ⟨fun j h => r.1 j (by omega),fun j h => r.2 j (by omega)⟩
  obtain ⟨i,h,t,k,y⟩ := x a q p
  unfold SigmaSieve.precise at y
  subst t
  exact ⟨i,show i+K ≤ L+K by omega,encode r (H:=K) (by omega) k⟩

#print axioms orbit
#print axioms encode
#print axioms forward
end
end SigmaDrift

/-! A sublinear edge collection gives a sublinear hitting list by taking a union of the small lists charged to individual edges. -/

namespace SigmaDrift
noncomputable section
open Finset
open scoped Classical
open SigmaSkew
open SigmaThreeMin (Step Row)

variable {N M L H B d h b a q r s c t j i : ℕ} {m z w e : ℚ}
variable {g : SigmaSkew.Frame} {p : Pair}
variable {x y D u v : ℤ}
variable {l k : ℚ}
variable {F : Finset ((ℚ × ℚ) × ℚ × ℚ)}

open SigmaSieve (Chain)
open SigmaPairTarget (H1 union_bound)

lemma inside {a q : ℕ → ℕ} (c : Chain N L a q) (b : i+H ≤ L) :
    Run N H (fun t => q (i+t)) (fun t => a (i+t)) := by
  intro t h
  have m := (c.1 (i+t+1) (by omega)).2.2.2.2.1
  have y : ¬3∣q (i+t+1) := by omega
  exact ⟨c.edge (i:=i+t) (by omega),y⟩

theorem graph_iff : H1 ↔ GraphTarget := by
  refine ⟨forward,?_⟩
  rintro ⟨L,d,T,l,v⟩
  obtain ⟨D,o⟩ := directed (2*(d+1)) (by omega)
  apply SigmaSieve.precise_iff.mpr
  refine ⟨L,2*d+1,max T D,l,?_⟩
  intro N n
  obtain ⟨F,a,f⟩ := v N (by omega)
  obtain ⟨c,u,w⟩ := o N (by omega)
  refine ⟨F.biUnion c,union_bound c a u,?_⟩
  intro a q r
  obtain ⟨i,j,k⟩ := f a q r
  obtain ⟨t,y,b⟩ := w F _ _ (inside r j) k
  change t < height d at y
  exact ⟨i+t,by omega,(q (i+t),a (i+t)),b,rfl⟩

#print axioms inside
#print axioms graph_iff
end
end SigmaDrift

/-! A predecessor is uniquely specified by the divisor q squared plus q plus one of the successor plus one. This gives a uniform subpower cost even for lists allowing a stationary step. -/

namespace SigmaDrift
noncomputable section
open Finset
open scoped Classical
open SigmaSkew
open SigmaThreeMin (Step Row)

variable {N M L H B d h b a q r s c t j i : ℕ} {m z w e : ℚ}
variable {g : SigmaSkew.Frame} {p : Pair}
variable {x y D u v : ℤ}
variable {l k : ℚ}
variable {F : Finset ((ℚ × ℚ) × ℚ × ℚ)}

open SigmaThreeMin (phi)

def prior (N : ℕ) (x : Pair) : Finset Pair :=
  (range (N^2+1) ×ˢ range (N^3+1)).filter (fun p => Step N p.1 p.2 x.1 x.2)

lemma seen (s : Step N q a r b) : (q,a) ∈ prior N (r,b) :=
  mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le s.src.base),
    mem_range.mpr (Nat.lt_succ_of_le s.src.other)⟩,s⟩

lemma prior_card (N : ℕ) (x : Pair) :
    (prior N x).card ≤ (x.2*x.1^2+1).divisors.card := by
  apply card_le_card_of_injOn (fun p : Pair => phi p.1)
  · intro i h
    have u := (mem_filter.mp h).2
    exact Nat.mem_divisors.mpr ⟨⟨i.2+1,u.eq.trans (Nat.mul_comm ..)⟩,Nat.succ_ne_zero _⟩
  rintro ⟨q,a⟩ h ⟨s,c⟩ l y
  have u : Step N q a x.1 x.2 := (mem_filter.mp h).2
  have v : Step N s c x.1 x.2 := (mem_filter.mp l).2
  change phi q=phi s at y
  have p : 0 < phi s := by unfold phi;omega
  have r := u.eq.symm.trans v.eq
  rw [y] at r
  obtain rfl := Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right p r)
  exact Prod.ext (u.left_q v) rfl

theorem one_back (h : ℕ) (ph : 0< h) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ x : Pair, ((prior N x).card+1)^h ≤ N := by
  obtain ⟨C,_,d⟩ := SigmaThreeMin.exists_card_divisors_pow_le (k:=2*h*7) (by omega)
  refine ⟨max (C+2) (2^(2*h)),?_⟩
  intro N n x
  obtain ⟨w,k⟩ := max_le_iff.mp n
  apply SigmaProgression.add_small _ (by rw [one_pow];omega) k
  rcases (prior N x).eq_empty_or_nonempty with e|⟨p,m⟩
  · rw [e,card_empty,zero_pow (by omega : 2*h≠0)]
    exact Nat.zero_le _
  have b := (mem_filter.mp m).2.dst.cap
  have u : x.2*x.1^2+1 ≤ N^6 := by
    have v := Nat.one_le_pow 5 N (by omega)
    have i := Nat.mul_le_mul_left (N^5) (by omega : 2≤ N)
    rw [show 6=5+1 by rfl,pow_succ N 5]
    omega
  apply (Nat.pow_le_pow_iff_left (by decide : 7≠0)).mp
  rw [←pow_mul]
  calc
    _ ≤ (x.2*x.1^2+1).divisors.card^(2*h*7) := Nat.pow_le_pow_left (prior_card N x) _
    _ ≤ C*(x.2*x.1^2+1) := d _
    _ ≤ N*N^6 := Nat.mul_le_mul (by omega) u
    _ = N^7 := by ring

#print axioms prior_card
#print axioms one_back
end
end SigmaDrift

/-! Iterate the predecessor bound for a fixed number of steps. A self-loop allows the hit to occur anywhere along the path. -/

namespace SigmaDrift
noncomputable section
open Finset
open scoped Classical
open SigmaSkew
open SigmaThreeMin (Step Row)

variable {N M L H B d h b a q r s c t j i : ℕ} {m z w e : ℚ}
variable {g : SigmaSkew.Frame} {p : Pair}
variable {x y D u v : ℤ}
variable {l k : ℚ}
variable {F : Finset ((ℚ × ℚ) × ℚ × ℚ)}

def back (N : ℕ) : ℕ → Pair → Finset Pair
  | 0, p => {p}
  | d+1, p => (insert p (prior N p)).biUnion (back N d)

lemma self_mem (N d : ℕ) (p : Pair) : p∈back N d p := by
  induction d with
  | zero => simp [back]
  | succ d ih => exact mem_biUnion.mpr ⟨p,mem_insert_self ..,ih⟩

lemma retrieve {q a : ℕ → ℕ}
    (s : ∀ i< L, Step N (q i) (a i) (q (i+1)) (a (i+1))) (l : i ≤ L) (v : i ≤ d) :
    (q 0,a 0) ∈ back N d (q i,a i) := by
  induction i generalizing d with
  | zero => exact self_mem ..
  | succ i ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [back]
      exact mem_biUnion.mpr ⟨(q i,a i),mem_insert_of_mem (seen (s i l)),
        ih (by omega) (by omega)⟩

lemma back_card (v : ∀ x : Pair, (prior N x).card+1 ≤ B)
    (i : ℕ) (p : Pair) : (back N i p).card ≤ B^i := by
  induction i generalizing p with
  | zero => simp [back]
  | succ i ih =>
    rw [back,pow_succ']
    exact (card_biUnion_le_card_mul _ _ _ (fun x _ => ih x)).trans
      (Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (v p)))

theorem retrieve_bound (L h : ℕ) (ph : 0< h) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ x : Pair, (back N L x).card^h ≤ N := by
  by_cases z : L=0
  · exact ⟨1,fun N n x => by simpa [z,back]⟩
  have p : 0< L*h := Nat.mul_pos (by omega) ph
  obtain ⟨K,f⟩ := one_back (L*h) p
  refine ⟨K,fun N n x => ?_⟩
  let B := (L*h).nthRoot N
  have v (x : Pair) : (prior N x).card+1 ≤ B := (Nat.le_nthRoot_iff p.ne').mpr (f N n x)
  refine (Nat.pow_le_pow_left (back_card v L x) _).trans ?_
  rw [←pow_mul]
  exact Nat.pow_nthRoot_le (Or.inl p.ne')

#print axioms retrieve
#print axioms retrieve_bound
end
end SigmaDrift

/-! The original common list also bounds all possible starting pairs. In the presence of one prescribed graph per position the count is subpower. -/

namespace SigmaDrift
noncomputable section
open Finset
open scoped Classical
open SigmaSkew
open SigmaThreeMin (Step Row)

variable {N M L H B d h b a q r s c t j i : ℕ} {m z w e : ℚ}
variable {g : SigmaSkew.Frame} {p : Pair}
variable {x y D u v : ℤ}
variable {l k : ℚ}
variable {F : Finset ((ℚ × ℚ) × ℚ × ℚ)}

open SigmaSieve (Chain)
open SigmaPairTarget (H1 union_bound)

def Starts : Prop :=
  ∃ L d T : ℕ, 0< L ∧ ∀ N ≥ T, ∃ S : Finset Pair, S.card^(d+1) ≤ N^d ∧
    ∀ a q : ℕ → ℕ, Chain N L a q → (q 0,a 0)∈S

theorem starts_iff : H1 ↔ Starts := by
  rw [SigmaSieve.precise_iff]
  constructor
  · rintro ⟨L,d,T,l,f⟩
    obtain ⟨K,k⟩ := retrieve_bound L (2*(d+1)) (by omega)
    refine ⟨L,2*d+1,max T K,l,?_⟩
    intro N n
    obtain ⟨U,u,w⟩ := f N (by omega)
    refine ⟨U.biUnion (back N L),union_bound _ u (k N (by omega)),?_⟩
    intro a q c
    obtain ⟨i,e,x,m,r⟩ := w a q c
    unfold SigmaSieve.precise at r
    subst x
    exact mem_biUnion.mpr ⟨_,m,retrieve (fun i h => c.edge h) e.le e.le⟩
  rintro ⟨L,d,T,l,f⟩
  refine ⟨L,d,T,l,?_⟩
  intro N n
  obtain ⟨U,u,w⟩ := f N n
  exact ⟨U,u,fun a q c => ⟨0,l,(q 0,a 0),w a q c,rfl⟩⟩

lemma product_size {U : Finset Pair} (f : Pair → Finset Pair) (ph : 0< h)
    (u : U.card^(2*h) ≤ N) (g : ∀ z, (f z).card^(2*h) ≤ N) :
    (U.biUnion f).card^h ≤ N := by
  let B := (2*h).nthRoot N
  have p : 0<2*h := by omega
  have c (z) : (f z).card ≤ B := (Nat.le_nthRoot_iff p.ne').mpr (g z)
  have d : U.card ≤ B := (Nat.le_nthRoot_iff p.ne').mpr u
  have y : (U.biUnion f).card ≤ B^2 :=
    (card_biUnion_le_card_mul _ _ _ (fun x _ => c x)).trans
      ((Nat.mul_le_mul_right _ d).trans (le_of_eq (sq B).symm))
  refine (Nat.pow_le_pow_left y _).trans ?_
  rw [←pow_mul]
  exact Nat.pow_nthRoot_le (Or.inl p.ne')

theorem word_starts (h : ℕ) (ph : 0< h) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ f : ℕ → Graph, ∃ S : Finset Pair, S.card^h ≤ N ∧
      ∀ q a : ℕ → ℕ, Run N (64*h) q a →
      (∀ i ≤ 64*h, On (f i).1 (f i).2 (q i,a i)) → (q 0,a 0)∈S := by
  obtain ⟨A,u⟩ := prescribed (2*h) (by omega)
  obtain ⟨B,v⟩ := retrieve_bound (64*h) (2*h) (by omega)
  refine ⟨max A B,?_⟩
  intro N n f
  obtain ⟨U,b,w⟩ := u N (by omega) f
  rw [show 32*(2*h)=64*h by omega] at w
  refine ⟨U.biUnion (back N (64*h)),product_size _ ph b (v N (by omega)),?_⟩
  intro q a c z
  obtain ⟨i,e,m⟩ := w q a c z
  exact mem_biUnion.mpr ⟨_,m,retrieve (fun i h => (c i h).1) e.le e.le⟩

#print axioms starts_iff
#print axioms word_starts
end
end SigmaDrift
