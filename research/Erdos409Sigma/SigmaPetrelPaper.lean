import SigmaIvyPaper

/-! A uniform divisibility budget for the variation of adjacent gcds in quartic prime paths. -/

/-! At a prime where the sampled output is a unit, a drop of the slope order is visible in the cofactor coefficients. -/

namespace SigmaPetrel
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y o : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma observed (w : Contact c d h s x y a z u v)
    (q : ¬ (p:ℤ) ∣ (a+1)*(x^2+x+1)-1)
    (drop : ord d < ord c) (low : 2*ord d < ord h) :
    ¬ Deep p (ord d+1) s := by
  intro hs
  have dd := Deep.of_le (p:=p) (x:=d) le_rfl
  have cc := Deep.of_le (p:=p) drop
  have a₀ : Deep p (2*ord d+1) (u-d^2*(x^2+x+1)) := by
    rw [w.norm,w.diff,show (d*x-c*y)^2+(d*x-c*y)*d+d^2-d^2*(x^2+x+1)=
      c*(c*y-d*(2*x+1))*y by ring]
    exact ((cc.mul (((cc.down (Nat.le_succ _)).right y).sub (dd.right _))).right _).down (by omega)
  have b₀ : Deep p (2*ord d+1) (v-(a+1)*d^2) := by
    rw [w.cofactor,add_sub_cancel_right]
    exact ((Deep.of_le low).right _).sub (((hs.right _).mul dd).down (by omega))
  have c₀ := Deep.of_le (p:=p) (order_pow w.right 2).ge
  have h₀ : Deep p (2*ord d) u := by
    have l := (a₀.down (Nat.le_succ _)).add (c₀.right (x^2+x+1))
    rw [sub_add_cancel] at l
    exact l
  have k₀ : Deep p (4*ord d+1) (((a+1)*(x^2+x+1)-1)*d^4) := by
    rw [show ((a+1)*(x^2+x+1)-1)*d^4 =
      -((u-d^2*(x^2+x+1))*((a+1)*d^2)+u*(v-(a+1)*d^2)) by
      linear_combination w.product]
    apply dvd_neg.mpr
    exact ((a₀.mul (c₀.left _)).down (by omega)).add ((h₀.mul b₀).down (by omega))
  have h₁ : Deep p 1 ((a+1)*(x^2+x+1)-1) :=
    k₀.cancel (by rw [order_pow w.right];omega) (pow_ne_zero 4 w.right)
  exact q (by simpa only [Deep,pow_one] using h₁)

#print axioms observed
end
end SigmaPetrel

/-! After a rise, the next derivative is integral to a specified depth. The depth propagates across low plateaux. -/

namespace SigmaPetrel
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y o : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma upward (w : Contact c d h s x y a z u v) (o : Turn c d h s t x y)
    (l : ord c < ord d) (e : ord h+2*ord c=ord b+2*ord d)
    (m : j ≤ ord d) (m' : j+ord c ≤ ord b) :
    Deep p j t :=
  (SigmaFern.after w o l).cancel (by rw [order_pow w.right];omega) (pow_ne_zero 3 w.right)

lemma transit (w : Contact c d h s x y a z u v) (o : Turn c d h s t x y)
    (m : 3*ord d+j ≤ ord h+ord c+ord d)
    (m' : 3*ord d+j ≤ ord h+2*ord c)
    (l : 2*ord d+j ≤ 2*ord c+k) (r : Deep p k s) : Deep p j t := by
  have a₀ := Deep.of_le (p:=p) (x:=c) le_rfl
  have a₁ := Deep.of_le (p:=p) (x:=d) le_rfl
  have a₂ := Deep.of_le (p:=p) (x:=h) le_rfl
  have a₃ := Deep.of_le (p:=p) (order_pow w.left 2).ge
  have u₀ : Deep p (3*ord d+j) (t*d^3) := by
    rw [o,sub_mul]
    exact ((((a₂.mul a₀).mul a₁).right _).down m).add
      ((((a₁.mul r).mul a₃).down (by omega)).sub ((((a₂.left _).right _).mul a₃).down m'))
  exact u₀.cancel (by rw [order_pow w.right];omega) (pow_ne_zero 3 w.right)

lemma guarded (w : Contact c d h s x y a z u v) (o : Turn c d h s t x y)
    (q : ¬ (p:ℤ) ∣ (a+1)*(x^2+x+1)-1) (l : 2*ord c ≤ ord h)
    (e : ord h+2*ord c=ord b+2*ord d) (j : Deep p (ord c) s) :
    ord c ≤ ord d ∧ (2*ord d ≤ ord b → Deep p (ord d) t) := by
  have r : ord c ≤ ord d := by
    by_contra! m
    exact observed w q m (by omega) (j.down m)
  refine ⟨r,fun b' => ?_⟩
  rcases r.eq_or_lt with f|f
  · exact transit w o (by omega) (by omega) (by omega) j
  · exact upward w o f e le_rfl (by omega)

#print axioms upward
#print axioms transit
#print axioms guarded
end
end SigmaPetrel

/-! Beyond an isolated high order the new low order is guarded and is no lower than the earlier low order. -/

namespace SigmaPetrel
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y o : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma beyond (w : Contact c d h s x y a z u v) (k : Contact d r b t y n A Z U V)
    (o : Turn c d h s t x y) (j : Turn d r b t R y n)
    (e : ord h+2*ord c=ord b+2*ord d)
    (up : ord c < ord d) (high : ord b < 2*ord d)
    (q : ¬ (p:ℤ) ∣ (A+1)*(y^2+y+1)-1) (w₀ : ord 3 = 0) :
    ord c ≤ ord r ∧ ord b ≤ 2*ord r ∧ 3*ord r ≤ ord b+ord d ∧
      4*ord r < ord b+2*ord d ∧ Deep p (ord r) R := by
  have z₀ := w.rise up
  have z₁ := SigmaFern.peak w k o e up high
  have z₂ : ord b ≤ 2*ord r := by
    by_contra! f
    exact observed k q (by omega) f (upward w o up e (by omega) (by omega))
  have z₃ : Deep p (ord b-ord r) t := upward w o up e (by omega) (by omega)
  refine ⟨by omega,z₂,by omega,by omega,?_⟩
  exact transit k j (by omega) (by omega) (by omega) z₃

#print axioms beyond
end
end SigmaPetrel

/-! A drop always occurs at a prime strictly smaller than the two primes sampled in the next row. -/

namespace SigmaPetrel
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaHazel (Deep order_pow)
open SigmaFern (h height record total linear)
open SigmaCypress (Good)
variable {f g l r : Frame} {L : ℤ} {t p N : ℕ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

def Safe (y : Site L t g) : Prop :=
  y.a.Prime ∧ y.q.Prime ∧ |L| < (y.a:ℤ)^2 ∧ |L| < (y.q:ℤ)^2

omit [Fact p.Prime] in
lemma eval (x : Site L t f) (y : Site L t g) (e : start g=finish f) :
    ((x.a:ℤ)+1)*((x.q:ℤ)^2+x.q+1)-1=y.a*(y.q:ℤ)^2 := by
  have w := congrArg (Polynomial.eval (t:ℚ)) e.symm
  simp only [start,finish,eval_sub,eval_add,eval_mul,eval_pow,eval_one,x.record.1,
    x.record.2,y.record.1,y.record.2] at w
  exact_mod_cast w

omit [Fact p.Prime] in
lemma less (x : Site L t f) {m : ℕ} (d : |L| < (m:ℤ)^2) (b : 0 < ord x.c) : p < m := by
  have k : (p:ℤ) ∣ x.c := by simpa only [Deep,pow_one] using
    (show Deep p 1 x.c from .of_le b)
  have q := Int.natAbs_dvd_natAbs.mpr k
  rw [Int.natAbs_natCast] at q
  have r := Nat.le_of_dvd (Int.natAbs_pos.mpr x.nz) q
  have u : x.c^2 ∣ L := (dvd_mul_left _ _).trans (dvd_of_eq (height x))
  have l : L≠0 := by
    rw [← height x]
    exact mul_ne_zero (SigmaHazel.leading x.model.cofactor
      (by rw [x.degree.two];decide)) (pow_ne_zero 2 x.nz)
  have w := Nat.le_of_dvd (Int.natAbs_pos.mpr l) (Int.natAbs_dvd_natAbs.mpr u)
  rw [Int.natAbs_pow] at w
  have j : L.natAbs < m^2 := by
    rw [←Int.natCast_natAbs] at d
    exact_mod_cast d
  exact lt_of_not_ge fun e => (w.trans_lt j).not_ge (Nat.pow_le_pow_left (e.trans r) _)

lemma unit (x : Site L t f) (y : Site L t g) (e : start g=finish f)
    (u : Safe y) (b : 0 < ord x.c) :
    ¬ (p:ℤ) ∣ ((x.a:ℤ)+1)*((x.q:ℤ)^2+x.q+1)-1 := by
  rw [eval x y e]
  have pr := (Fact.out : p.Prime)
  intro j
  have k : p ∣ y.a*y.q^2 := by exact_mod_cast j
  rcases pr.dvd_mul.mp k with d|d
  · exact (less x u.2.2.1 b).ne ((Nat.prime_dvd_prime_iff_eq pr u.1).mp d)
  · exact (less x u.2.2.2 b).ne ((Nat.prime_dvd_prime_iff_eq pr u.2.1).mp (pr.dvd_of_dvd_pow d))

#print axioms Safe
#print axioms eval
#print axioms less
#print axioms unit
end
end SigmaPetrel

/-! A lower bound on prime orders persists after the first rise, with one order of lookback. -/

namespace SigmaPetrel
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaHazel (Deep order_pow)
open SigmaFern (h height record total linear)
open SigmaCypress (Good)
variable {f g l r : Frame} {L : ℤ} {t p N : ℕ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

def Stable (p : ℕ) (y : Site L t g) :=
  4*padicValInt p y.c ≤ padicValInt p L ∧ Deep p (padicValInt p y.c) (linear y)

def Keep (p k : ℕ) (x : Site L t f) (y : Site L t g) :=
  (k ≤ padicValInt p y.c ∧ Stable p y) ∨
    (k ≤ padicValInt p x.c ∧ padicValInt p x.c < padicValInt p y.c)

lemma enter (x : Site L t f) (y : Site L t g) (e : start g=finish f)
    (up : ord x.c < ord y.c) (lo : 4*ord y.c ≤ ord L) : Stable p y := by
  obtain ⟨⟨_,_,_,u⟩,z⟩ := record x y e
  have q := total (p:=p) y
  exact ⟨lo,upward u z up ((total x).trans q.symm) le_rfl (by omega)⟩

lemma safe_step (y : Site L t g) (z : Site L t l) (b : start l=finish g)
    (v : Safe z) (s : Stable p y) (k : ℕ) (a : k ≤ ord y.c) : Keep p k y z := by
  obtain ⟨⟨_,_,_,u⟩,d⟩ := record y z b
  have f := total (p:=p) y
  have j := total (p:=p) z
  rcases s with ⟨s,t⟩
  rcases lt_or_ge (ord y.c) (ord z.c) with up|down
  · exact Or.inr ⟨a,up⟩
  have e : ord y.c=ord z.c := by
    by_contra! m
    have g : ord z.c < ord y.c := by omega
    exact observed u (unit y z b v (by omega)) g (by omega) (t.down g)
  exact Or.inl ⟨by omega,by omega,transit u d (by omega) (by omega) (by omega) t⟩

#print axioms Stable
#print axioms Keep
#print axioms enter
#print axioms safe_step
end
end SigmaPetrel

/-! The conditions on the sampled primes rule out any loss of the recorded lower bound, including at three. -/

namespace SigmaPetrel
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaHazel (Deep order_pow)
open SigmaFern (h height record total linear)
open SigmaCypress (Good)
variable {f g l r : Frame} {L : ℤ} {t p N : ℕ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma away (x : Site L t f) (y : Site L t g) (z : Site L t l)
    (e : start g=finish f) (b : start l=finish g)
    (k : Good x) (j : Good y) (d : Good z) (u : ord x.c < ord y.c) :
    ord 3=0 := by
  by_contra! m
  have t : (p:ℤ) ∣ 3 := by
    simpa only [Deep,pow_one] using (show Deep p 1 3 from .of_le (by omega))
  have l₀ : p=3 := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp
    (by exact_mod_cast t)
  rw [l₀] at u
  exact u.not_ge (SigmaCypress.middle x y z e b k j d).2.1

theorem high_next (x : Site L t f) (y : Site L t g) (z : Site L t l)
    (e : start g=finish f) (b : start l=finish g)
    (k : Good x) (j : Good y) (d : Good z) (v : Safe z)
    (u : ord x.c < ord y.c) (a : ord L < 4*ord y.c) :
    ord x.c ≤ ord z.c ∧ ord L ≤ 2*(ord y.c+ord z.c) ∧
      ord y.c+3*ord z.c ≤ ord L ∧ Stable p z := by
  obtain ⟨⟨_,_,_,w⟩,o⟩ := record x y e
  obtain ⟨⟨_,_,_,w'⟩,o'⟩ := record y z b
  have f := total (p:=p) y
  obtain ⟨n,s,g,h,r⟩ := beyond w w' o o' ((total x).trans f.symm)
    u (by omega) (unit y z b v (by omega)) (away x y z e b k j d u)
  exact ⟨n,by omega,by omega,by omega,r⟩

lemma pass (x : Site L t f) (y : Site L t g) (z : Site L t l)
    (e : start g=finish f) (b : start l=finish g)
    (k : Good x) (j : Good y) (d : Good z) (v : Safe z) {i : ℕ}
    (s : Keep p i x y) : Keep p i y z := by
  rcases s with ⟨n,r⟩|⟨n,r⟩
  · exact safe_step y z b v r i n
  rcases le_or_gt (4*ord y.c) (ord L) with a|a
  · exact safe_step y z b v (enter x y e r a) i (n.trans r.le)
  obtain ⟨m,_,_,w⟩ := high_next x y z e b k j d v r a
  exact Or.inl ⟨n.trans m,w⟩

#print axioms away
#print axioms high_next
#print axioms pass
end
end SigmaPetrel

/-! The starting order of each strict rise bounds every later order from below. -/

namespace SigmaPetrel
noncomputable section
open Polynomial Finset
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

structure Point (L : ℤ) (t : ℕ) where
  F : Frame
  site : Site L t F
  good : Good site
  safe : Safe site

def C (x : Point L t) := x.site.c

def Path (X : ℕ → Point L t) (K : ℕ) : Prop :=
  ∀ i < K,start (X (i+1)).F=finish (X i).F

variable {X : ℕ → Point L t}

lemma Path.iterate (h : Path X K) (v : Keep p k (X i).site (X (i+1)).site)
    (e : i ≤ j) (l : j < K) : Keep p k (X j).site (X (j+1)).site := by
  induction j, e using Nat.le_induction with
  | base => exact v
  | succ j e ih =>
    exact pass _ _ _ (h j (by omega)) (h (j+1) l)
      (X j).good (X (j+1)).good (X (j+2)).good (X (j+2)).safe (ih (by omega))

theorem Path.floor (h : Path X K) (e : i < j) (l : j ≤ K)
    (u : ord (C (X i)) < ord (C (X (i+1)))) : ord (C (X i)) ≤ ord (C (X j)) := by
  have v : Keep p (ord (C (X i))) (X i).site (X (i+1)).site := Or.inr ⟨le_rfl,u⟩
  obtain _|j := j
  · omega
  rcases h.iterate v (j:=j) (by omega) (by omega) with ⟨b,_⟩|⟨b,c⟩
  · exact b
  · exact b.trans c.le

#print axioms Point
#print axioms C
#print axioms Path
#print axioms Path.iterate
#print axioms Path.floor
end
end SigmaPetrel

/-! Once an adjacent minimum increases, its new value bounds every later site. -/

namespace SigmaPetrel
noncomputable section
open Polynomial Finset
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

def level (p : ℕ) (X : ℕ → Point L t) (i : ℕ) :=
  min (padicValInt p (C (X i))) (padicValInt p (C (X (i+1))))

lemma Path.reset (h : Path X K) (a : i+2 ≤ K)
    (u : ord (C (X i)) < ord (C (X (i+1)))) :
    Keep p (level p X (i+1)) (X (i+1)).site (X (i+2)).site := by
  have s := pass (p:=p) (i:=0) _ _ _ (h i (by omega)) (h (i+1) (by omega))
    (X i).good (X (i+1)).good (X (i+2)).good (X (i+2)).safe (Or.inr ⟨Nat.zero_le _,u⟩)
  rcases s with ⟨_,q⟩|⟨_,q⟩
  · exact Or.inl ⟨min_le_right _ _,q⟩
  · exact Or.inr ⟨min_le_left _ _,q⟩

theorem Path.no_loss (h : Path X K) (a : i+2 ≤ K)
    (u : ord (C (X i)) < ord (C (X (i+1)))) (d : i < j) (w : j ≤ K) :
    level p X (i+1) ≤ ord (C (X j)) := by
  by_cases k : j=i+1
  · rw [k];exact min_le_left _ _
  obtain _|j := j
  · omega
  rcases h.iterate (h.reset a u) (j:=j) (by omega) (by omega) with ⟨q,_⟩|⟨q,r⟩
  · exact q
  · exact q.trans r.le

theorem Path.valley (h : Path X K) (b : i < j) (l : j < K)
    (a : level p X i < level p X (i+1)) : level p X (i+1) ≤ level p X j := by
  have u : ord (C (X i)) < ord (C (X (i+1))) := by unfold level at a;omega
  exact le_min (h.no_loss (by omega) u b l.le)
    (h.no_loss (by omega) u (by omega) (by omega))

#print axioms level
#print axioms Path.reset
#print axioms Path.no_loss
#print axioms Path.valley
end
end SigmaPetrel

/-! Each increase is permanent, so total upward and downward variation are bounded by opposite endpoints. -/

namespace SigmaPetrel
noncomputable section
open Finset
open scoped Classical
variable {p i j k n K N : ℕ} {w : ℕ → ℕ}

lemma monotone_gains (v : ∀ i j,i < j → j ≤ n → w i < w (i+1) → w (i+1) ≤ w j)
    (l : k ≤ j) (r : j ≤ n) :
    (∑ i ∈ range k,(w (i+1)-w i)) ≤ w j := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    by_cases a : w k < w (k+1)
    · have f := v k j l r a
      have b := ih (j:=k) le_rfl (by omega)
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.add_zero]
      exact ih (by omega) r

lemma changes (w : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n,(w (i+1)-w i))+w 0 = (∑ i ∈ range n,(w i-w (i+1)))+w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    omega

lemma variations (v : ∀ i j,i < j → j ≤ n → w i < w (i+1) → w (i+1) ≤ w j) :
    (∑ i ∈ range n,(w (i+1)-w i)) ≤ w n ∧
    (∑ i ∈ range n,(w i-w (i+1))) ≤ w 0 :=
  ⟨monotone_gains v le_rfl le_rfl, by
    have := monotone_gains v le_rfl le_rfl
    have := changes w n
    omega⟩

#print axioms monotone_gains
#print axioms changes
#print axioms variations
end
end SigmaPetrel

/-! For each direction multiply the reduced numerators. The resulting two integers divide the two endpoint values. -/

namespace SigmaPetrel
noncomputable section
open Finset
open scoped Classical
variable {p i j k n K N : ℕ} {w : ℕ → ℕ}

def gain (a b : ℕ) := a / a.gcd b

lemma gain_pos {a b : ℕ} (h : 0 < a) : 0 < gain a b :=
  Nat.div_pos (Nat.gcd_le_left _ h) (Nat.gcd_pos_of_pos_left _ h)

lemma order_gain {a b : ℕ} (u : 0 < a) (v : 0 < b) (p : ℕ) :
    (gain a b).factorization p = a.factorization p - b.factorization p := by
  rw [gain,Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_gcd u.ne' v.ne']
  change a.factorization p - min (a.factorization p) (b.factorization p) = _
  omega

def changeUp (w : ℕ → ℕ) (n : ℕ) := ∏ i ∈ range n,gain (w (i+1)) (w i)
def changeDown (w : ℕ → ℕ) (n : ℕ) := ∏ i ∈ range n,gain (w i) (w (i+1))

lemma endpoint (h : ∀ i,0 < w i) (a : ∀ p : ℕ,p.Prime →
    ∀ i j,i < j → j ≤ n → (w i).factorization p < (w (i+1)).factorization p →
      (w (i+1)).factorization p ≤ (w j).factorization p) :
    changeUp w n ∣ w n ∧ changeDown w n ∣ w 0 := by
  have u : 0 < changeUp w n := prod_pos fun _ _ => gain_pos (h _)
  have v : 0 < changeDown w n := prod_pos fun _ _ => gain_pos (h _)
  rw [←Nat.factorization_le_iff_dvd u.ne' (h n).ne',←Nat.factorization_le_iff_dvd v.ne' (h 0).ne']
  constructor
  · intro p
    by_cases hp : p.Prime
    · rw [changeUp,Nat.factorization_prod_apply (fun _ _ => (gain_pos (h _)).ne')]
      simp_rw [order_gain (h _) (h _)]
      exact (variations (w:=fun i => (w i).factorization p) (a p hp)).1
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp];exact Nat.zero_le _
  · intro p
    by_cases hp : p.Prime
    · rw [changeDown,Nat.factorization_prod_apply (fun _ _ => (gain_pos (h _)).ne')]
      simp_rw [order_gain (h _) (h _)]
      exact (variations (w:=fun i => (w i).factorization p) (a p hp)).2
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp];exact Nat.zero_le _

#print axioms gain
#print axioms gain_pos
#print axioms order_gain
#print axioms changeUp
#print axioms changeDown
#print axioms endpoint
end
end SigmaPetrel

/-! The products of all reduced adjacent gcd ratios divide the common quartic coefficient, regardless of path length. -/

namespace SigmaPetrel
noncomputable section
open Polynomial Finset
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

def overlap (X : ℕ → Point L t) (i : ℕ) :=
  (C (X i)).natAbs.gcd (C (X (i+1))).natAbs

omit [Fact p.Prime] in
lemma positive (X : ℕ → Point L t) (i : ℕ) : 0 < overlap X i :=
  Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (X i).site.nz)

lemma levels (X : ℕ → Point L t) (i : ℕ) :
    (overlap X i).factorization p=level p X i := by
  rw [overlap,C,C,Nat.factorization_gcd (Int.natAbs_ne_zero.mpr (X i).site.nz)
    (Int.natAbs_ne_zero.mpr (X (i+1)).site.nz)]
  change min ((C (X i)).natAbs.factorization p) ((C (X (i+1))).natAbs.factorization p) = _
  rw [Nat.factorization_def _ (Fact.out : p.Prime),Nat.factorization_def _ (Fact.out : p.Prime)]
  rfl

omit [Fact p.Prime] in
lemma divides (X : ℕ → Point L t) (i : ℕ) : overlap X i ^ 2 ∣ L.natAbs := by
  have a : C (X i)^2 ∣ L := (dvd_mul_left _ _).trans (dvd_of_eq (height (X i).site))
  have b := Int.natAbs_dvd_natAbs.mpr a
  rw [Int.natAbs_pow] at b
  exact (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left ..) _).trans b

omit [Fact p.Prime] in
theorem Path.bounds (w : Path X (n+1)) :
    changeUp (overlap X) n ∣ overlap X n ∧ changeDown (overlap X) n ∣ overlap X 0 := by
  apply endpoint (positive X)
  intro p hp i j b l a
  have : Fact p.Prime := ⟨hp⟩
  simp only [levels] at a ⊢
  exact w.valley b (by omega) a

omit [Fact p.Prime] in
theorem Path.budget (w : Path X (n+1)) :
    changeUp (overlap X) n * changeDown (overlap X) n ∣ L.natAbs := by
  obtain ⟨u,v⟩ := w.bounds
  apply (Nat.pow_dvd_pow_iff (show (2:ℕ)≠0 by decide)).mp
  rw [mul_pow,sq L.natAbs]
  exact mul_dvd_mul ((pow_dvd_pow_of_dvd u _).trans (divides X n))
    ((pow_dvd_pow_of_dvd v _).trans (divides X 0))

#print axioms overlap
#print axioms positive
#print axioms levels
#print axioms divides
#print axioms Path.bounds
#print axioms Path.budget
end
end SigmaPetrel
