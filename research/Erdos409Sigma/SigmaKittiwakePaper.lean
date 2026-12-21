import SigmaFulmarPaper

/-! Slope estimates with exponent arbitrarily close to one fourth in integral quartic paths. -/

/-! A small fraction for the normalized norm pays for the fourth power of the next slope. -/

namespace SigmaKittiwake
noncomputable section
open Finset
open SigmaPetrel (Point C Path level overlap changeUp changeDown)
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaHazel (Deep order_pow)
open SigmaFern (h height record total linear)
open SigmaCypress (Good)
variable {f g l r : Frame} {L : ℤ} {t p N : ℕ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {K i j k n : ℕ}
variable {X : ℕ → Point L t}

open SigmaGannet
open SigmaFulmar (cap normalized system)
variable {a b c d r u v s z x y A D B : ℤ}

omit [Fact p.Prime] in
theorem payment (w : SigmaHazel.Contact c d b s x y a z u v)
    (k : b*c^2=L) (f : u*D=A*d^2) (o : 0 < A) (q : 0 < D) :
    d^4 ∣ L*A^2*D := by
  apply from_primes (pow_ne_zero 4 w.right)
  intro p hp
  have m : L ≠ 0 := k ▸ mul_ne_zero w.quad (pow_ne_zero 2 w.left)
  have n := mul_ne_zero m (pow_ne_zero 2 o.ne')
  have v₀ := congrArg (padicValInt p) f
  rw [padicValInt.mul w.nonzero.1 q.ne',padicValInt.mul o.ne' (pow_ne_zero 2 w.right),
    order_pow w.right] at v₀
  have l := congrArg (padicValInt p) k
  rw [padicValInt.mul w.quad (pow_ne_zero 2 w.left),order_pow w.left] at l
  apply Deep.of_le
  rw [padicValInt.mul n q.ne',padicValInt.mul m (pow_ne_zero 2 o.ne'),
    order_pow o.ne',order_pow w.right]
  rcases le_or_gt (padicValInt p d) (padicValInt p c) with e|e
  · have := SigmaHolly.cost w e
    omega
  have j := w.rise e
  have r := w.norm_order e
  omega

omit [Fact p.Prime] in
theorem size (w : SigmaHazel.Contact c d b s x y a z u v)
    (k : b*c^2=L) (f : u*D=A*d^2) (o : 0 < A) (q : 0 < D)
    (g : A ≤ B) (e : D ≤ B) : |d|^4 ≤ |L| *B^3 := by
  have m : L ≠ 0 := k ▸ mul_ne_zero w.quad (pow_ne_zero 2 w.left)
  have n := mul_ne_zero (mul_ne_zero m (pow_ne_zero 2 o.ne')) q.ne'
  have h := Int.le_of_dvd (abs_pos.mpr n) ((dvd_abs _ _).mpr ((abs_dvd _ _).mpr (payment w k f o q)))
  rw [abs_pow,abs_mul,abs_mul,abs_pow,abs_of_pos o,abs_of_pos q] at h
  refine h.trans ?_
  rw [mul_assoc,pow_succ B 2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ o.le g _) e q.le (sq_nonneg _))
    (abs_nonneg _)

#print axioms payment
#print axioms size
end
end SigmaKittiwake

/-! At the prime three the extra norm order is at most one, preventing two consecutive degeneracies. -/

namespace SigmaKittiwake
noncomputable section
open Finset
open SigmaPetrel (Point C Path level overlap changeUp changeDown)
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaHazel (Deep order_pow)
open SigmaFern (h height record total linear)
open SigmaCypress (Good)
variable {f g l r : Frame} {L : ℤ} {t p N : ℕ}
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local notation "ord" => padicValInt 3
variable {K i j k n : ℕ}
variable {X : ℕ → Point L t}

open SigmaGannet
open SigmaFulmar (cap normalized system)
variable {a b c d r u v s z x y A D B : ℤ}

lemma three : ord 3=1 := padicValInt.self (by decide : 1 < (3:ℕ))

lemma unramified (w : SigmaHazel.Contact c d b s x y a z u v) (e : ord c = ord d) :
    2*ord d ≤ ord u ∧ ord u ≤ 2*ord d+1 := by
  have q := SigmaGannet.floor (p:=3) w
  rw [e,min_self] at q
  refine ⟨q,?_⟩
  by_contra! a
  obtain ⟨m,k⟩ := exact_shift w e.ge (by rw [three];omega)
  have j : Deep 3 (2*ord d+1) ((2*z+d)^2) := by
    rw [show (2*z+d)^2=4*u-3*d^2 by rw [w.identity];ring]
    exact ((Deep.of_le (p:=3) (x:=u) a.le).left 4).sub (.of_le (by
      rw [padicValInt.mul (by decide : (3:ℤ)≠0) (pow_ne_zero 2 w.right),order_pow w.right,three]
      omega))
  have f := j.le (pow_ne_zero 2 m)
  rw [order_pow m,k] at f
  omega

lemma interior (g : Path X n) (l : i+3 ≤ n) :
    ord (C (X (i+1)))=ord (C (X (i+2))) :=
  SigmaCypress.equal (X i).site (X (i+1)).site (X (i+2)).site (X (i+3)).site
    (g i (by omega)) (g (i+1) (by omega)) (g (i+2) (by omega))
    (X i).good (X (i+1)).good (X (i+2)).good (X (i+3)).good

theorem fork (g : Path X 6) :
    radius X 2≠3*radius X 3 ∨ radius X 3≠3*radius X 4 := by
  by_contra! h
  obtain ⟨⟨_,a⟩,_⟩ := edge g (i:=2) (by decide)
  obtain ⟨⟨_,b⟩,_⟩ := edge g (i:=4) (by decide)
  have u := unramified a (interior (i:=1) g (by decide))
  have v := unramified b (interior (i:=3) g (by decide))
  have k : ord (C (X 3))=ord (C (X 5)) :=
    (interior (i:=2) g (by decide)).trans (interior (i:=3) g (by decide))
  have d := congrArg (padicValInt 3) h.1
  rw [padicValInt.mul (by decide : (3:ℤ)≠0) (positive X 3).ne',h.2,
    padicValInt.mul (by decide : (3:ℤ)≠0) (positive X 4).ne',three] at d
  change _ ∧ ord (radius X 2) ≤ 2*ord (C (X 3))+1 at u
  change 2*ord (C (X 5)) ≤ ord (radius X 4) ∧ _ at v
  omega

#print axioms three
#print axioms unramified
#print axioms interior
#print axioms fork
end
end SigmaKittiwake

/-! A seven-row estimate with the fourth power and an explicit correction for changes in adjacent gcds. -/

namespace SigmaKittiwake
noncomputable section
open Finset
open SigmaPetrel (Point C Path level overlap changeUp changeDown)
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaHazel (Deep order_pow)
open SigmaFern (h height record total linear)
open SigmaCypress (Good)
variable {f g l r : Frame} {L : ℤ} {t p N : ℕ}
variable {K i j k n : ℕ}
variable {X : ℕ → Point L t}

open SigmaGannet
open SigmaFulmar (cap normalized system)
variable {a b c d r u v s z x y A D B : ℤ}

def constant : ℤ := cap (48*((3:ℤ)^10)^3)^3

lemma constant_pos : 0 < constant := by
  unfold constant cap
  positivity

lemma budget (X : ℕ → Point L t) (n : ℕ) :
    cap (48*multiplier X n^3)^3=constant*(cost X n:ℤ)^720 := by
  unfold constant cap multiplier charge
  ring

lemma choose (g : Path X 6) (l : 2 ≤ i) (b : i ≤ 3)
    (e : radius X i ≠ 3*radius X (i+1)) :
    |C (X (i+2))|^4 ≤ |L| *(constant*(cost X 5:ℤ)^720) := by
  obtain ⟨m,a,b',h',q,k,r⟩ := system (n:=5) g l (by omega)
  have s : m≠3*(2*multiplier X 5) := by
    intro y
    apply e
    apply mul_left_cancel₀ (show 2*multiplier X 5 ≠ 0 by
      have := mult_pos X 5
      positivity)
    rw [r,y]
    ring
  obtain ⟨A,D,u,v,w,d,f⟩ := normalized q k s (form X (i+1))
  obtain ⟨⟨_,j⟩,_⟩ := edge g (i:=i+1) (by omega)
  rw [←budget]
  exact size j (height (X (i+1)).site) f u v w d

theorem seven (g : Path X 6) :
    ∃ i,4 ≤ i ∧ i ≤ 5 ∧ |C (X i)|^4 ≤ |L| *(constant*(cost X 5:ℤ)^720) := by
  rcases fork g with v|v
  · exact ⟨4,le_rfl,by decide,choose g (i:=2) le_rfl (by decide) v⟩
  · exact ⟨5,by decide,le_rfl,choose g (i:=3) (by decide) le_rfl v⟩

#print axioms constant
#print axioms constant_pos
#print axioms budget
#print axioms choose
#print axioms seven
end
end SigmaKittiwake

/-! Combine disjoint intervals of changes by multiplication, paying for the shared endpoints only once. -/

namespace SigmaKittiwake
noncomputable section
open Finset
open SigmaPetrel (Point C Path level overlap changeUp changeDown)
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaHazel (Deep order_pow)
open SigmaFern (h height record total linear)
open SigmaCypress (Good)
variable {f g l r : Frame} {L : ℤ} {t p N : ℕ}
variable {K i j k n : ℕ}
variable {X : ℕ → Point L t}

open SigmaGannet
open SigmaFulmar (cap normalized system)
variable {a b c d r u v s z x y A D B : ℤ}

def segment (X : ℕ → Point L t) (i j : ℕ) := X (i+j)

lemma translate (g : Path X n) (l : i+k ≤ n) : Path (segment X i) k := by
  intro j hj
  rw [segment,segment,←Nat.add_assoc]
  exact g (i+j) (by omega)

lemma change (X : ℕ → Point L t) (i j : ℕ) :
    overlap (segment X i) j=overlap X (i+j) := by
  simp only [overlap,segment,Nat.add_assoc]

lemma combine (X : ℕ → Point L t) (i j : ℕ) :
    cost X (i+j)=cost X i * cost (segment X i) j := by
  unfold cost changeUp changeDown
  rw [prod_range_add,prod_range_add]
  simp only [change,Nat.add_assoc]
  ac_rfl

theorem split (X : ℕ → Point L t) (k : ℕ) :
    (∏ i ∈ range k,cost (segment X (5*i)) 5) = cost X (5*k) := by
  induction k with
  | zero => simp [cost,changeUp,changeDown]
  | succ k ih => rw [prod_range_succ,ih,Nat.mul_succ,combine]

theorem cheap_interval (g : Path X (5*k+1)) (q : 0 < k) :
    ∃ i < k, cost (segment X (5*i)) 5 ^ k ≤ L.natAbs := by
  let f := fun i => cost (segment X (5*i)) 5
  obtain ⟨i,d,a⟩ := exists_min_image (range k) f ⟨0,mem_range.mpr q⟩
  have h₀ : L≠0 := by
    have n := (X 0).site.nz
    exact (height (X 0).site) ▸ mul_ne_zero
      (SigmaHazel.leading (X 0).site.model.cofactor
        (by rw [(X 0).site.degree.two];decide)) (pow_ne_zero 2 n)
  refine ⟨i,mem_range.mp d,?_⟩
  have weak (j : ℕ) (w : j ≤ k) : f i ^ j ≤ ∏ m ∈ range j,f m := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [prod_range_succ,pow_succ]
      exact Nat.mul_le_mul (ih (by omega)) (a _ (mem_range.mpr w))
  calc
    f i ^ k ≤ ∏ j ∈ range k,f j := weak _ le_rfl
    _ = cost X (5*k) := split X k
    _ ≤ L.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr h₀) g.budget

#print axioms segment
#print axioms translate
#print axioms change
#print axioms combine
#print axioms split
#print axioms cheap_interval
end
end SigmaKittiwake

/-! The least slope on a sufficiently long integral quartic path has exponent at most one fourth plus any positive margin. -/

namespace SigmaKittiwake
noncomputable section
open Finset
open SigmaPetrel (Point C Path level overlap changeUp changeDown)
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaHazel (Deep order_pow)
open SigmaFern (h height record total linear)
open SigmaCypress (Good)
variable {f g l r : Frame} {L : ℤ} {t p N : ℕ}
variable {K i j k n : ℕ}
variable {X : ℕ → Point L t}

open SigmaGannet
open SigmaFulmar (cap normalized system)
variable {a b c d r u v s z x y A D B : ℤ}

lemma amplify {b : ℕ} (e : b^(720*k) ≤ L.natAbs)
    (d : |x|^4 ≤ |L| *(constant*(b:ℤ)^720)) :
    |x|^(4*k) ≤ constant^k * |L|^(k+1) := by
  have c : (b:ℤ)^(720*k) ≤ |L| := by rw [←Int.natCast_natAbs];exact_mod_cast e
  have w := pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ |x|^4) d k
  rw [←pow_mul,mul_pow,mul_pow,←pow_mul] at w
  apply w.trans
  rw [pow_succ,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left c (by positivity)) (pow_nonneg constant_pos.le _)

theorem fourth (g : Path X (3600*k+1)) (q : 0 < k) :
    ∃ i,4 ≤ i ∧ i ≤ 3600*k ∧ |C (X i)|^(4*k) ≤ constant^k * |L|^(k+1) := by
  have v : Path X (5*(720*k)+1) := by rwa [←mul_assoc]
  obtain ⟨j,l,e⟩ := cheap_interval v (by omega)
  obtain ⟨i,m,h,t⟩ := seven (translate (i:=5*j) g (by omega))
  exact ⟨5*j+i,by omega,by omega,amplify e t⟩

#print axioms amplify
#print axioms fourth
end
end SigmaKittiwake
