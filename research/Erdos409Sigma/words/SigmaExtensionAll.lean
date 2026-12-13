import Mathlib

/-! The extension graph is connected when a truth value on occurrences that only depends on the left letter and only depends on the right letter is constant. This includes the empty word. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

variable {A S : Type} {w : ℕ → A} {s : ℕ → S} {f : A → S → S}
variable {i j l r m d : ℕ}

def Match (w : ℕ → A) (i j l : ℕ) := ∀ t< l, w (i+t)=w (j+t)

def Uniform (w : ℕ → A) := ∀ i l, ∃ R : ℕ, ∀ j, ∃ d≤ R, Match w i (j+d) l

def ConnectedAt (w : ℕ → A) (l : ℕ) :=
  ∀ (i : ℕ) (P : ℕ → Prop),
    (∀ b c, Match w b i l → Match w c i l → w (b+l)=w (c+l) → (P b ↔ P c)) →
    (∀ b c, Match w (b+1) i l → Match w (c+1) i l → w b=w c → (P (b+1) ↔ P (c+1))) →
    ∀ j, Match w j i l → (P j ↔ P i)

lemma Match.refl (w : ℕ → A) (i l : ℕ) : Match w i i l := fun _ _ => rfl
lemma Match.symm (h : Match w i j l) : Match w j i l := fun t ht => (h t ht).symm

lemma Match.trans {b : ℕ} (h : Match w i j l) (g : Match w j b l) :
    Match w i b l := fun t ht => (h t ht).trans (g t ht)

lemma Match.mono (h : Match w i j l) (le : r≤ l) : Match w i j r :=
  fun t ht => h t (ht.trans_le le)

lemma Match.drop (h : Match w i j (d+l)) : Match w (i+d) (j+d) l := by
  intro t ht
  rw [add_assoc,add_assoc]
  exact h _ (by omega)

lemma Match.snoc (h : Match w i j l) (z : w (i+l)=w (j+l)) : Match w i j (l+1) := by
  intro t ht
  by_cases e : t=l
  · exact e ▸ z
  exact h _ (by omega)

lemma Match.cons (h : Match w (i+1) (j+1) l) (z : w i=w j) : Match w i j (l+1) := by
  rintro (_|t) ht
  · exact z
  simpa only [show i+1+t=i+(t+1) by omega,show j+1+t=j+(t+1) by omega] using
    (h t (by omega))

#print axioms Match.drop
#print axioms Match.snoc
#print axioms Match.cons
end
end SigmaExtension

/-! Each occurrence of a long enough word transports its possible initial states injectively into a later fiber. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

variable {A S : Type} {w : ℕ → A} {s : ℕ → S} {f : A → S → S}
variable {i j l r m d : ℕ}

structure Path (w : ℕ → A) (s : ℕ → S) (f : A → S → S) : Prop where
  inj : ∀ i, Injective (f (w i))
  edge : ∀ i, s (i+1)=f (w i) (s i)

def move (f : A → S → S) (w : ℕ → A) (i : ℕ) : ℕ → S → S
  | 0 => id
  | t+1 => f (w (i+t)) ∘ move f w i t

lemma Path.mono (h : Path w s f) (i d : ℕ) : Injective (move f w i d) := by
  induction d with
  | zero => exact injective_id
  | succ n ih => exact (h.inj _).comp ih

lemma Path.travel (h : Path w s f) (e : Match w i j d) :
    move f w i d (s j)=s (j+d) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [move,comp_apply,ih (e.mono (by omega)),e n (by omega),←h.edge,add_assoc]

variable [Fintype S]

def fiber (w : ℕ → A) (s : ℕ → S) (i l : ℕ) : Finset S :=
  univ.filter (fun x => ∃ j, Match w i j l ∧ s j=x)

lemma at_fiber {x : S} : x∈fiber w s i l ↔ ∃ j, Match w i j l ∧ s j=x := by
  simp [fiber]

lemma shrink (w : ℕ → A) (s : ℕ → S) (i : ℕ) (le : l≤ r) :
    fiber w s i r ⊆ fiber w s i l := by
  intro x hx
  obtain ⟨j,e,y⟩ := at_fiber.mp hx
  exact at_fiber.mpr ⟨j,e.mono le,y⟩

lemma fiber_eq (s : ℕ → S) (e : Match w i j l) :
    fiber w s i l=fiber w s j l := by
  ext a
  rw [at_fiber,at_fiber]
  exact ⟨fun ⟨b,h,y⟩ => ⟨b,e.symm.trans h,y⟩,fun ⟨b,h,y⟩ => ⟨b,e.trans h,y⟩⟩

lemma Path.mapping (h : Path w s f) (i d l : ℕ) :
    (fiber w s i (d+l)).image (move f w i d) ⊆ fiber w s (i+d) l := by
  intro a ha
  obtain ⟨x,mx,rfl⟩ := mem_image.mp ha
  obtain ⟨j,e,rfl⟩ := at_fiber.mp mx
  exact at_fiber.mpr ⟨j+d,e.drop,(h.travel (e.mono (by omega))).symm⟩

#print axioms Path.travel
#print axioms fiber_eq
#print axioms Path.mapping
end
end SigmaExtension

/-! Uniform recurrence stabilizes the number of possible states at every long factor. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

variable {A S : Type} {w : ℕ → A} {s : ℕ → S} {f : A → S → S}
variable {i j l r m d : ℕ}

variable [Fintype S]

def Stable (w : ℕ → A) (s : ℕ → S) (m l : ℕ) :=
  ∀ i r, l≤ r → (fiber w s i r).card=m

lemma Path.long (h : Path w s f) (u : Uniform w) :
    ∃ m l : ℕ, Stable w s m l := by
  let P (m : ℕ) := ∃ i r, (fiber w s i r).card=m
  have ex : ∃ m, P m := ⟨_,0,0,rfl⟩
  obtain ⟨i,t,mt⟩ := Nat.find_spec ex
  obtain ⟨R,z⟩ := u i t
  refine ⟨Nat.find ex,R+t,?_⟩
  intro j l le
  obtain ⟨b,br,e⟩ := z j
  apply le_antisymm _ (Nat.find_min' ex ⟨j,l,rfl⟩)
  have a := card_le_card (h.mapping j b t)
  rw [card_image_of_injective _ (h.mono _ _),←fiber_eq s e,mt] at a
  exact (card_le_card (shrink w s j (show b+t≤ l by omega))).trans a

lemma Stable.move (a : Stable w s m l) (h : Path w s f) (i : ℕ) :
    (fiber w s i l).image (f (w i)) = fiber w s (i+1) l := by
  have v := h.mapping i 1 l
  have r : fiber w s i (1+l)=fiber w s i l :=
    eq_of_subset_of_card_le (shrink _ _ _ (by omega))
      ((a i l le_rfl).trans (a i (1+l) (by omega)).symm).le
  rw [r] at v
  apply eq_of_subset_of_card_le v
  rw [card_image_of_injective _ (h.mono i 1),a _ _ le_rfl,a _ _ le_rfl]

#print axioms Path.long
#print axioms Stable.move
end
end SigmaExtension

/-! Descending along connected extension graphs gives an invariant state set for each label. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

variable {A S : Type} {w : ℕ → A} {s : ℕ → S} {f : A → S → S}
variable {i j l r m d : ℕ}

variable [Fintype S]

lemma Stable.descend (a : Stable w s m (l+1)) (h : Path w s f) (c : ConnectedAt w l) :
    Stable w s m l := by
  intro i r le
  by_cases g : l+1≤ r
  · exact a i r g
  have er : r=l := by omega
  subst r
  have eq : fiber w s i l=fiber w s i (l+1) := by
    apply Subset.antisymm _ (shrink w s i (by omega))
    intro x hx
    obtain ⟨j,mt,rfl⟩ := at_fiber.mp hx
    have t := c i (fun b => s j∈fiber w s b (l+1))
    have e : ∀ b, Match w b i l → (s j∈fiber w s b (l+1) ↔ s j∈fiber w s i (l+1)) := by
      apply t
      · intro b k u v z
        rw [fiber_eq s ((u.trans v.symm).snoc z)]
      intro b k u v z
      rw [←a.move h b,←a.move h k,z,fiber_eq s ((u.trans v.symm).cons z)]
    exact (e j mt.symm).mp (at_fiber.mpr ⟨j,Match.refl w j (l+1),rfl⟩)
  rw [eq]
  exact a i (l+1) le_rfl

lemma Path.stable (h : Path w s f) (u : Uniform w)
    (c : ∀ t≥ l, ConnectedAt w t) : ∃ m, Stable w s m l := by
  obtain ⟨m,k,r⟩ := h.long u
  refine ⟨m,?_⟩
  induction k with
  | zero => exact fun i t _ => r i t (Nat.zero_le _)
  | succ k ih =>
    by_cases e : l≤ k
    · exact ih (r.descend h (c k e))
    exact fun i t ht => r i t (by omega)

theorem Path.invariant (h : Path w s f) (u : Uniform w) (c : ∀ l, ConnectedAt w l) :
    ∀ i, (Set.range s).image (f (w i))=Set.range s := by
  obtain ⟨m,a⟩ := h.stable (l:=0) u (fun t _ => c t)
  have e (i) : (↑(fiber w s i 0) : Set S)=Set.range s := by
    ext x
    change x∈fiber w s i 0 ↔ ∃ j, s j=x
    simp [at_fiber,Match]
  intro i
  rw [←e i,←coe_image,a.move h i,e,e]

#print axioms Stable.descend
#print axioms Path.stable
#print axioms Path.invariant
end
end SigmaExtension

/-! Over a prime field, a nonempty proper fiber has an average that follows the same affine law. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

variable {A S : Type} {w : ℕ → A} {s : ℕ → S} {f : A → S → S}
variable {i j l r m d : ℕ}

variable {p : ℕ} [Fact p.Prime] {z : ℕ → ZMod p}

def mean (T : Finset (ZMod p)) := (∑ x∈T, x)/(T.card : ZMod p)

def lin (a b : A → ZMod p) (c : A) (x : ZMod p) := a c*x + b c

lemma mean_image {T : Finset (ZMod p)} (ne : T.Nonempty) (no : 0∉T)
    {a b : A → ZMod p} {c : A} (h : Injective (lin a b c)) :
    mean (T.image (lin a b c))=lin a b c (mean T) := by
  have t := card_lt_univ_of_notMem no
  rw [ZMod.card] at t
  have nz : (T.card : ZMod p)≠0 := fun e =>
    Nat.not_dvd_of_pos_of_lt (card_pos.mpr ne) t ((ZMod.natCast_eq_zero_iff ..).mp e)
  rw [mean,mean,card_image_of_injective _ h,sum_image h.injOn]
  simp only [lin,sum_add_distrib,sum_const,nsmul_eq_mul]
  field_simp
  rw [Finset.mul_sum]

theorem mean_path {a b : A → ZMod p} (h : Path w z (lin a b)) (no : ∀ i, z i≠0)
    (u : Uniform w) (c : ∀ t≥ l, ConnectedAt w t) :
    ∃ y : ℕ → ZMod p, (∀ i j, Match w i j l → y i=y j) ∧
      ∀ i, y (i+1)=lin a b (w i) (y i) := by
  obtain ⟨m,e⟩ := h.stable u c
  refine ⟨fun i => mean (fiber w z i l),fun i j g => congrArg mean (fiber_eq z g),?_⟩
  intro i
  have mem : z i∈fiber w z i l := at_fiber.mpr ⟨i,Match.refl w i l,rfl⟩
  have nz : 0∉fiber w z i l := by
    intro zero
    obtain ⟨j,_,h0⟩ := at_fiber.mp zero
    exact no j h0
  dsimp only
  rw [←e.move h i]
  convert mean_image ⟨_,mem⟩ nz (h.inj i) using 3

#print axioms mean_image
#print axioms mean_path
end
end SigmaExtension

/-! If arbitrarily long prefixes have finite-state lifts, one initial state works forever. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

variable {A S : Type} {w : ℕ → A} {s : ℕ → S} {f : A → S → S}
variable {i j l r m d : ℕ}

variable [Fintype S]

omit [Fintype S] in
lemma follow (f : A → S → S) (w : ℕ → A) (i : ℕ) (a : S) :
    move f w 0 (i+1) a=f (w i) (move f w 0 i a) := by
  rw [move,comp_apply,zero_add]

theorem lift_avoiding (g : ∀ i, Injective (f (w i))) (a : S)
    (h : ∀ d : ℕ, ∃ y : ℕ → S, ∀ i< d, y i≠a ∧ y (i+1)=f (w i) (y i)) :
    ∃ z : ℕ → S, Path w z f ∧ ∀ i, z i≠a := by
  suffices ∃ b : S, ∀ i, move f w 0 i b≠a by
    obtain ⟨b,e⟩ := this
    exact ⟨fun i => move f w 0 i b,⟨g,fun i => follow _ _ _ _⟩,e⟩
  by_contra! fail
  choose n eq using fail
  let H := univ.sup n
  obtain ⟨y,safe⟩ := h (H+1)
  have v : ∀ i≤ H, move f w 0 i (y 0)=y i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => rw [follow,ih (by omega),(safe i (by omega)).2]
  have l : n (y 0)≤ H := le_sup (mem_univ _)
  exact (safe _ (Nat.lt_succ_of_le l)).1 ((v _ l).symm.trans (eq _))

#print axioms lift_avoiding
end
end SigmaExtension

/-! Affine transport for successive simple prime visits with bounded positive cofactors. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {p : ℕ} [Fact p.Prime]

def Prefix (c : ℕ → ℕ) (k R : ℕ) :=
  ∃ x q : ℕ → ℕ, ∀ i< k, x i=c i*q i ∧ (q i).Prime ∧ R< q i ∧
    (c i).Coprime (q i) ∧ x (i+1)+1=σ 1 (x i)

def Admits (c : ℕ → ℕ) := ∀ k R, Prefix c k R

def Bounded (c : ℕ → ℕ) (B : ℕ) := ∀ i, 0< c i ∧ c i≤ B

def slope (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod p := (σ 1 n : ZMod p) / (n : ZMod p)
def addend (p n : ℕ) : ZMod p := (σ 1 n : ZMod p) - 1

lemma sigma_bound (n : ℕ) : σ 1 n≤ n^2 := by
  rw [sigma_one_apply,pow_two]
  calc
    _ ≤ ∑ _∈n.divisors, n := sum_le_sum fun _ h => Nat.divisor_le h
    _ = n.divisors.card*n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self _)

lemma cast_small (pos : 0< n) (small : n< p) : (n : ZMod p)≠0 :=
  fun e => (Nat.not_dvd_of_pos_of_lt pos small) ((ZMod.natCast_eq_zero_iff ..).mp e)

lemma Bounded.nz (h : Bounded c B) (large : B^2< p) (i : ℕ) : (c i : ZMod p)≠0 :=
  cast_small (h i).1 ((h i).2.trans_lt ((Nat.le_self_pow (by decide : 2≠0) _).trans_lt large))

lemma Bounded.inj (h : Bounded c B) (large : B^2< p) (i : ℕ) :
    Injective (lin (slope p) (addend p) (c i)) := by
  have a : slope p (c i)≠0 :=
    div_ne_zero (cast_small (sigma_pos 1 _ (h i).1.ne')
      ((sigma_bound _).trans_lt ((Nat.pow_le_pow_left (h i).2 _).trans_lt large))) (h.nz large i)
  intro x y e
  exact mul_left_cancel₀ a (add_right_cancel e)

#print axioms Bounded.inj
end
end SigmaExtension

/-! Large simple prime factors supply a residue path avoiding zero at every sufficiently large modulus. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {p : ℕ} [Fact p.Prime]

lemma Admits.path (h : Admits c) (b : Bounded c B) (large : B^2< p) :
    ∃ z : ℕ → ZMod p, Path c z (lin (slope p) (addend p)) ∧ ∀ i, z i≠0 := by
  apply lift_avoiding (b.inj large)
  intro k
  obtain ⟨x,q,e⟩ := h k p
  refine ⟨fun i => (x i : ZMod p),?_⟩
  intro i hi
  obtain ⟨form,pr,big,co,step⟩ := e i hi
  have cn := b.nz large i
  have pp : p.Prime := Fact.out
  constructor
  · have qn : (q i : ZMod p)≠0 := by
      intro zero
      have z := (Nat.dvd_prime pr).mp ((ZMod.natCast_eq_zero_iff ..).mp zero)
      have := pp.one_lt
      omega
    change (x i : ZMod p)≠0
    rw [form,Nat.cast_mul]
    exact mul_ne_zero cn qn
  rw [form,isMultiplicative_sigma.map_mul_of_coprime co,show σ 1 (q i)=q i+1 from by
    simpa [sum_range_succ,add_comm] using
      (show σ 1 (q i^1)=∑ j∈range (1+1),q i^j from sigma_one_apply_prime_pow pr)] at step
  have r : (x (i+1) : ZMod p)+1=(σ 1 (c i) : ZMod p)*((q i : ZMod p)+1) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using congrArg (fun n : ℕ => (n : ZMod p)) step
  simp only [form,Nat.cast_mul,lin,slope,addend]
  rw [←mul_assoc,div_mul_cancel₀ _ cn]
  linear_combination r

theorem modular (h : Admits c) (b : Bounded c B) (large : B^2< p)
    (u : Uniform c) (conn : ∀ t≥ l, ConnectedAt c t) :
    ∃ y : ℕ → ZMod p, (∀ i j, Match c i j l → y i=y j) ∧
      ∀ i, (c i : ZMod p)*y (i+1)=(σ 1 (c i) : ZMod p)*y i+
        (c i : ZMod p)*((σ 1 (c i) : ZMod p)-1) := by
  obtain ⟨z,ok,nz⟩ := h.path b large
  obtain ⟨y,eq,step⟩ := mean_path ok nz u conn
  refine ⟨y,eq,?_⟩
  intro i
  have cn := b.nz large i
  rw [step,lin,slope,addend,mul_add,←mul_assoc,mul_div_cancel₀ _ cn]

#print axioms Admits.path
#print axioms modular
end
end SigmaExtension

/-! Connected extension graphs including the empty word force all cofactor maps to have the same fixed point. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {p : ℕ} [Fact p.Prime]

def price (n : ℕ) := n*(σ 1 n-1)
def drift (n : ℕ) := σ 1 n-n

lemma sigma_self {a : ℕ} (pos : 0< a) : a≤σ 1 a := by
  rw [sigma_one_apply]
  exact single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,pos.ne'⟩)

lemma shared_mod (h : Admits c) (b : Bounded c B) (large : B^2< p)
    (u : Uniform c) (conn : ∀ t, ConnectedAt c t) :
    ∃ y : ZMod p, ∀ i, (price (c i) : ZMod p)= (drift (c i) : ZMod p)*y := by
  obtain ⟨y,eq,edge⟩ := modular h b large u (l:=0) (fun t _ => conn t)
  have all (i : ℕ) : y i=y 0 := eq _ _ (by intro t ht; omega)
  refine ⟨-y 0,?_⟩
  intro i
  have e := edge i
  rw [all (i+1),all i] at e
  have le := sigma_self (b i).1
  rw [price,drift,Nat.cast_mul,Nat.cast_sub ((b i).1.trans_le le),Nat.cast_one,Nat.cast_sub le]
  linear_combination -e

lemma lift_equal {n m : ℕ} (B : ℕ)
    (eq : ∀ p : ℕ, p.Prime → B< p → (n : ZMod p)= (m : ZMod p)) : n=m := by
  obtain ⟨p,le,pr⟩ := Nat.exists_infinite_primes (B+n+m+1)
  exact ((ZMod.natCast_eq_natCast_iff n m p).mp (eq p pr (by omega))).eq_of_lt_of_lt
    (by omega) (by omega)

theorem shared (h : Admits c) (b : Bounded c B) (u : Uniform c)
    (conn : ∀ t, ConnectedAt c t) (i j : ℕ) :
    price (c i)*drift (c j)=price (c j)*drift (c i) := by
  apply lift_equal (B^2)
  intro p pr large
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨y,e⟩ := shared_mod h b large u conn
  rw [Nat.cast_mul,Nat.cast_mul,e i,e j]
  ring

#print axioms shared_mod
#print axioms shared
end
end SigmaExtension

/-! Integer coefficients of the composed affine maps, before division by the product of the cofactors. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}

def bottom (c : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => bottom c i k*c (i+k)

def topCoeff (c : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => topCoeff c i k*σ 1 (c (i+k))

def bias (c : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => σ 1 (c (i+k))*bias c i k+bottom c i k*price (c (i+k))

def Clean (c : ℕ → ℕ) := ∀ i j, (c i).Coprime (σ 1 (c j))

lemma Clean.top (h : Clean c) (i j n : ℕ) : (c i).Coprime (topCoeff c j n) := by
  induction n with
  | zero => exact Nat.coprime_one_right _
  | succ n ih => exact ih.mul_right (h i _)

lemma starts (c : ℕ → ℕ) (i n : ℕ) :
    c i∣bottom c i (n+1) ∧ c i∣bias c i (n+1) := by
  induction n with
  | zero => simp [bottom,bias,price]
  | succ n ih =>
    rw [bottom,bias]
    exact ⟨dvd_mul_of_dvd_left ih.1 _,dvd_add (dvd_mul_of_dvd_right ih.2 _)
      (dvd_mul_of_dvd_left ih.1 _)⟩

lemma composed {R : Type} [CommSemiring R] {y : ℕ → R} (i k : ℕ)
    (h : ∀ r< k, (c (i+r) : R)*y (i+r+1)=(σ 1 (c (i+r)) : R)*y (i+r)+(price (c (i+r)) : R)) :
    (bottom c i k : R)*y (i+k) = (topCoeff c i k : R)*y i+(bias c i k : R) := by
  induction k with
  | zero => simp [bottom,topCoeff,bias]
  | succ k ih =>
    have e := ih (fun r hr => h r (by omega))
    have a := h k (Nat.lt_succ_self k)
    rw [bottom,topCoeff,bias,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_mul,←add_assoc,mul_assoc,a,mul_add,
      mul_left_comm (bottom c i k : R) (σ 1 (c (i+k)) : R),e]
    ring

#print axioms Clean.top
#print axioms starts
#print axioms composed
end
end SigmaExtension

/-! A modular solution agrees after traversing any two identical factors of the given length. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}

structure LocalMean (c : ℕ → ℕ) (l p : ℕ) (y : ℕ → ZMod p) : Prop where
  local_eq : ∀ i j, Match c i j l → y i=y j
  edge : ∀ i, (c i : ZMod p)*y (i+1)=(σ 1 (c i) : ZMod p)*y i+(price (c i) : ZMod p)

lemma local_exists [Fact p.Prime] (h : Admits c) (b : Bounded c B) (large : B^2< p)
    (u : Uniform c) (conn : ∀ t≥ l, ConnectedAt c t) :
    ∃ y : ℕ → ZMod p, LocalMean c l p y := by
  obtain ⟨y,eq,a⟩ := modular h b large u conn
  refine ⟨y,eq,?_⟩
  intro i
  rw [a,price,Nat.cast_mul,Nat.cast_sub ((b i).1.trans_le (sigma_self (b i).1)),Nat.cast_one]

lemma LocalMean.same [Fact p.Prime] {y : ℕ → ZMod p} (r : LocalMean c l p y)
    (b : Bounded c B) (large : B^2< p) (e : Match c i j l) :
    y (i+l)=y (j+l) := by
  suffices ∀ t≤ l, y (i+t)=y (j+t) from this l le_rfl
  intro t ht
  induction t with
  | zero => exact r.local_eq _ _ e
  | succ t ih =>
    have eq := e t (by omega)
    apply mul_left_cancel₀ (b.nz large (i+t))
    rw [←add_assoc,←add_assoc j,r.edge,eq,ih (by omega),r.edge]

lemma LocalMean.loop {y : ℕ → ZMod p} (r : LocalMean c l p y) (i n : ℕ)
    (e : y (i+n)=y i) :
    ((bottom c i n : ZMod p)-(topCoeff c i n : ZMod p))*y i=(bias c i n : ZMod p) := by
  rw [sub_mul,sub_eq_iff_eq_add,add_comm (bias c i n : ZMod p)]
  simpa only [e] using composed (c:=c) (y:=y) i n (fun j _ => r.edge _)

#print axioms local_exists
#print axioms LocalMean.same
#print axioms LocalMean.loop
end
end SigmaExtension

/-! The determinant of the two affine return equations vanishes over the integers. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}

lemma returns_after (u : Uniform c) (a j l : ℕ) :
    ∃ n : ℕ, Match c a (j+(n+1)) l := by
  obtain ⟨_,r⟩ := u a l
  obtain ⟨n,_,e⟩ := r (j+1)
  exact ⟨n,by rwa [show j+(n+1)=j+1+n by omega]⟩

lemma loop_identity (h : Admits c) (b : Bounded c B) (u : Uniform c)
    (conn : ∀ t≥ l, ConnectedAt c t) (e : Match c i j l)
    (r : Match c (i+l) (i+l+n) l) (s : Match c (i+l) (j+l+m) l) :
    bottom c (i+l) n*bias c (j+l) m + topCoeff c (j+l) m*bias c (i+l) n =
      topCoeff c (i+l) n*bias c (j+l) m + bottom c (j+l) m*bias c (i+l) n := by
  apply lift_equal (B^2)
  intro p pr large
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨y,g⟩ := local_exists h b large u conn
  have st := g.same b large e
  have a := g.loop _ _ (g.local_eq _ _ r).symm
  have v := g.loop (j+l) m ((g.local_eq _ _ s).symm.trans st)
  rw [←st] at v
  simp only [Nat.cast_add,Nat.cast_mul,←a,←v]
  ring

lemma loop_dvd (h : Admits c) (b : Bounded c B) (u : Uniform c) (clean : Clean c)
    (conn : ∀ t≥ l, ConnectedAt c t) (e : Match c i j l)
    (s : Match c (i+l) (j+l+m) l) : c (i+l)∣bias c (j+l) m := by
  obtain ⟨n,r⟩ := returns_after u (i+l) (i+l) l
  have z := loop_identity h b u conn e r s
  obtain ⟨g,a⟩ := starts c (i+l) n
  apply (clean.top (i+l) (i+l) (n+1)).dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right a (bottom c (j+l) m))).mpr
  rw [←z]
  exact dvd_add (dvd_mul_of_dvd_left g _) (dvd_mul_of_dvd_right a _)

#print axioms loop_identity
#print axioms loop_dvd
end
end SigmaExtension

/-! Divisibility at the far end of a return transfers to its beginning before reduction by the large prime. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}

lemma ordinary {c p x y : ℕ} (cp : 0< c) (pr : p.Prime) (co : c.Coprime p)
    (eq : x=c*p) (step : y+1=σ 1 x) : c*y=σ 1 c*x+price c := by
  rw [eq,isMultiplicative_sigma.map_mul_of_coprime co,show σ 1 p=p+1 from by
    simpa [sum_range_succ,add_comm] using
      (show σ 1 (p^1)=∑ r∈range (1+1),p^r from sigma_one_apply_prime_pow pr)] at step
  rw [eq,price]
  have pos := sigma_pos 1 _ cp.ne'
  have z : y=σ 1 c*p+(σ 1 c-1) := by rw [mul_add,mul_one] at step; omega
  rw [z]
  ring

lemma transfer (h : Admits c) (b : Bounded c B) (clean : Clean c)
    (eq : c (j+m)=c i) (dvd : c i∣bias c j m) : c i∣c j := by
  obtain ⟨x,q,block⟩ := h (j+m+1) B
  have z : bottom c j m*x (j+m) = topCoeff c j m*x j+bias c j m := by
    apply composed (R:=ℕ) (c:=c) (y:=x)
    intro r hr
    obtain ⟨form,pr,_,co,step⟩ := block (j+r) (by omega)
    simpa using ordinary (b (j+r)).1 pr co form step
  have a := (block (j+m) (by omega)).1
  rw [eq] at a
  have fin : c i∣x (j+m) := ⟨_,a⟩
  have y : c i∣x j := by
    apply (clean.top i j m).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left dvd).mpr
    rw [←z]
    exact dvd_mul_of_dvd_right fin _
  obtain ⟨form,pr,big,_⟩ := block j (by omega)
  rw [form] at y
  have cop : (q j).Coprime (c i) :=
    pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (b i).1 ((b i).2.trans_lt big))
  exact cop.symm.dvd_of_dvd_mul_right y

lemma next_dvd (h : Admits c) (b : Bounded c B) (u : Uniform c) (clean : Clean c)
    (conn : ∀ t≥ l, ConnectedAt c t) (e : Match c i j l) : c (i+l)∣c (j+l) := by
  obtain ⟨m,s⟩ := returns_after u (i+l) (j+l) (l+1)
  have x : c (j+l+(m+1))=c (i+l) := (s 0 (by omega)).symm
  exact transfer h b clean x (loop_dvd h b u clean conn e (s.mono (by omega)))

#print axioms ordinary
#print axioms transfer
#print axioms next_dvd
end
end SigmaExtension

/-! Every length-l factor has a unique follower, hence the whole cofactor word is periodic from the start. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}

theorem follower (h : Admits c) (b : Bounded c B) (u : Uniform c) (clean : Clean c)
    (conn : ∀ t≥ l, ConnectedAt c t) (e : Match c i j l) : c (i+l)=c (j+l) :=
  Nat.dvd_antisymm (next_dvd h b u clean conn e) (next_dvd h b u clean conn e.symm)

theorem identical_tails (h : Admits c) (b : Bounded c B) (u : Uniform c) (clean : Clean c)
    (conn : ∀ t≥ l, ConnectedAt c t) (e : Match c i j l) (n : ℕ) :
    c (i+n)=c (j+n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lt : n< l
    · exact e n lt
    have v : Match c (i+(n-l)) (j+(n-l)) l := by
      intro r hr
      rw [add_assoc,add_assoc]
      exact ih _ (by omega)
    have z := follower h b u clean conn v
    rwa [add_assoc,add_assoc,Nat.sub_add_cancel (by omega : l≤ n)] at z

theorem periodic (h : Admits c) (b : Bounded c B) (u : Uniform c) (clean : Clean c)
    (conn : ∀ t≥ l, ConnectedAt c t) :
    ∃ d : ℕ, 0< d ∧ ∀ i, c (i+d)=c i := by
  obtain ⟨n,r⟩ := returns_after u 0 0 l
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  intro i
  simpa only [zero_add,add_comm (n+1) i] using identical_tails h b u clean conn r.symm i

theorem constant (h : Admits c) (b : Bounded c B) (u : Uniform c) (clean : Clean c)
    (conn : ∀ t, ConnectedAt c t) (i : ℕ) : c i=c 0 :=
  follower (l:=0) (i:=i) (j:=0) h b u clean (fun t _ => conn t) (by intro t ht;omega)

#print axioms follower
#print axioms identical_tails
#print axioms periodic
#print axioms constant
end
end SigmaExtension

/-! Squarefree bases squared under the modulo-three restriction give the required coprimality. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}

variable {r : ℕ}

def phi3 (n : ℕ) := n^2+n+1

lemma phi3_sigma {q : ℕ} (pr : q.Prime) : σ 1 (q^2)=phi3 q := by
  rw [sigma_one_apply_prime_pow pr]
  simp [sum_range_succ,phi3]
  ring

lemma phi3_clean {r : ℕ} (pr : r.Prime) (rem : r%3=2) (q : ℕ) :
    r.Coprime (phi3 q) := by
  apply pr.coprime_iff_not_dvd.mpr
  intro g
  have h := Nat.modEq_zero_iff_dvd.mpr g
  have h3 : q^3 ≡ 1 [MOD r] := by
    have a := (h.mul_right q).add (Nat.ModEq.refl 1)
    have b : phi3 q*q+1=q^3+phi3 q := by unfold phi3; ring
    rw [b,zero_mul,zero_add] at a
    exact h.add_right_cancel (by simpa using a : q^3+phi3 q ≡ 1+0 [MOD r])
  have cp : q.Coprime r := by
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    intro e
    have z := Nat.modEq_zero_iff_dvd.mp (h3.symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_pow e (by decide : 3≠0))))
    exact pr.not_dvd_one z
  have h1 := Nat.ModEq.pow_card_sub_one_eq_one pr cp
  rw [show r-1=3*(r/3)+1 by omega,pow_succ,pow_mul] at h1
  have e := ((h3.pow (r/3)).mul_right q).symm.trans h1
  rw [one_pow,one_mul] at e
  have z : 1^2+1+1 ≡ 0 [MOD r] :=
    (((e.pow 2).add e).add (Nat.ModEq.refl 1)).symm.trans h
  have dv : r ∣ 3 := Nat.modEq_zero_iff_dvd.mp z
  have := (Nat.dvd_prime Nat.prime_three).mp dv
  have := pr.one_lt
  omega

lemma squarefree_sigma (h : Squarefree n) :
    σ 1 (n^2) = ∏ q∈n.primeFactors,phi3 q := by
  have e : n^2=∏ q∈n.primeFactors,q^2 := by
    rw [prod_pow,Nat.prod_primeFactors_of_squarefree h]
  rw [e,isMultiplicative_sigma.map_prod (fun q => q^2) n.primeFactors (fun _ hi _ hj ne =>
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
        (Nat.prime_of_mem_primeFactors hj)).mpr ne).pow _ _)]
  exact prod_congr rfl fun q hq => phi3_sigma (Nat.prime_of_mem_primeFactors hq)

lemma avoid_one (h : Squarefree n) (clean : ¬3 ∣ σ 1 (n^2)) (hr : r∈n.primeFactors) :
    r%3≠1 := by
  intro g
  apply clean
  rw [squarefree_sigma h]
  apply dvd_trans _ (dvd_prod_of_mem phi3 hr)
  apply Nat.dvd_of_mod_eq_zero
  rw [phi3,Nat.add_mod,Nat.add_mod (r^2),Nat.pow_mod,g]

lemma avoid_cross {m : ℕ} (h : Squarefree n) (hn : ¬3 ∣ σ 1 (n^2))
    (g : Squarefree m) (hm : ¬3 ∣ σ 1 (m^2)) : (n^2).Coprime (σ 1 (m^2)) := by
  apply Nat.Coprime.pow_left
  apply Nat.coprime_of_dvd
  intro r pr dv
  have a := avoid_one h hn (Nat.mem_primeFactors.mpr ⟨pr,dv,h.ne_zero⟩)
  by_cases z : r%3=0
  · have := (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero z)
    rw [show r=3 by omega]
    exact hm
  apply pr.coprime_iff_not_dvd.mp
  rw [squarefree_sigma g]
  exact Nat.Coprime.prod_right fun q _ => phi3_clean pr (by omega) q

def Regular (c : ℕ → ℕ) := ∀ i, (∃ u, Squarefree u ∧ c i=u^2) ∧ ¬3 ∣ σ 1 (c i)

lemma Regular.clean (h : Regular c) : Clean c := by
  intro i j
  obtain ⟨⟨u,sq,e⟩,no⟩ := h i
  obtain ⟨⟨v,sw,f⟩,nr⟩ := h j
  rw [e] at no
  rw [f] at nr
  rw [e,f]
  exact avoid_cross sq no sw nr

theorem regular_period (h : Admits c) (b : Bounded c B) (u : Uniform c) (r : Regular c)
    (conn : ∀ t≥ l, ConnectedAt c t) :
    ∃ d : ℕ, 0< d ∧ ∀ i, c (i+d)=c i := periodic h b u r.clean conn

#print axioms Regular.clean
#print axioms regular_period
end
end SigmaExtension

/-! A nonempty compact shift space contains a minimal subsystem. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

variable {A : Type} [TopologicalSpace A] [CompactSpace A]

def shift (n : ℕ) (w : ℕ → A) : ℕ → A := fun i => w (n+i)

def Subshift (X : Set (ℕ → A)) :=
  X.Nonempty ∧ IsClosed X ∧ ∀ w∈X, ∀ n, shift n w∈X

lemma minimal_space {X : Set (ℕ → A)} (h : Subshift X) :
    ∃ Y ⊆ X, Minimal Subshift Y := by
  refine zorn_superset_nonempty {Z | Subshift Z} ?_ X h
  intro D sub chain non
  let _ : Nonempty D := non.to_subtype
  have a (x : D) : Subshift x.val := sub x.property
  let t : D → Set (ℕ → A) := Subtype.val
  have dr : Directed (· ⊇ ·) t := by
    intro i j
    rcases chain.total i.property j.property with e|e
    · exact ⟨i,Set.Subset.rfl,e⟩
    exact ⟨j,e,Set.Subset.rfl⟩
  have ne := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t dr
    (fun i => (a i).1) (fun i => (a i).2.1.isCompact) (fun i => (a i).2.1)
  refine ⟨⋂ i, t i,⟨ne,isClosed_iInter fun i => (a i).2.1,?_⟩,
    fun Z hz => Set.iInter_subset t (⟨Z,hz⟩ : D)⟩
  intro w hw n
  exact Set.mem_iInter.mpr fun i => (a i).2.2 w (Set.mem_iInter.mp hw i) n

#print axioms minimal_space
end
end SigmaExtension

/-! A finite subcover of the minimal subsystem bounds all gaps to a given factor. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [CompactSpace A]
variable {w v : ℕ → A} {i j l : ℕ}

omit [CompactSpace A] in
lemma cylinder_open (w : ℕ → A) (i l : ℕ) :
    IsOpen {v : ℕ → A | ∀ r< l, w (i+r)=v r} := by
  let pi : (ℕ → A) → (Fin l → A) := fun v r => v r.val
  have cp : Continuous pi := continuous_pi fun r => continuous_apply r.val
  let x : Fin l → A := fun r => w (i+r.val)
  have e : {v : ℕ → A | ∀ r< l, w (i+r)=v r}=pi ⁻¹' {x} := by
    ext v
    change (∀ r< l, w (i+r)=v r) ↔ pi v=x
    exact ⟨fun h => funext fun r => (h _ r.isLt).symm,
      fun h r hr => (congrFun h ⟨r,hr⟩).symm⟩
  rw [e]
  exact (isOpen_discrete _).preimage cp

theorem minimal_uniform {X : Set (ℕ → A)} (h : Minimal Subshift X) (hw : w∈X) :
    Uniform w := by
  intro i l
  let U (n : ℕ) := {v : ℕ → A | ∀ r< l, w (i+r)=v (n+r)}
  have op (n) : IsOpen (U n) :=
    (cylinder_open w i l).preimage (show Continuous (shift n) from
      continuous_pi fun r => continuous_apply (n+r))
  have cov : X ⊆ ⋃ n, U n := by
    intro v hv
    by_contra bad
    have sub : Subshift (X ∩ (⋃ n, U n)ᶜ) := by
      refine ⟨⟨v,hv,bad⟩,h.1.2.1.inter (isOpen_iUnion op).isClosed_compl,?_⟩
      intro z hz n
      refine ⟨h.1.2.2 z hz.1 n,?_⟩
      intro mem
      obtain ⟨b,hb⟩ := Set.mem_iUnion.mp mem
      apply hz.2
      refine Set.mem_iUnion.mpr ⟨n+b,?_⟩
      intro r hr
      rw [add_assoc]
      exact hb r hr
    have a := h.2 sub Set.inter_subset_left hw
    exact a.2 (Set.mem_iUnion.mpr ⟨i,fun _ _ => rfl⟩)
  obtain ⟨T,t⟩ := h.1.2.1.isCompact.elim_finite_subcover U op cov
  refine ⟨T.sup id,?_⟩
  intro j
  obtain ⟨n,hn,g⟩ := Set.mem_iUnion₂.mp (t (h.1.2.2 w hw j))
  refine ⟨n,le_sup (f:=id) hn,?_⟩
  intro r hr
  rw [add_assoc]
  exact g r hr

theorem select_uniform {X : Set (ℕ → A)} (h : Subshift X) : ∃ w∈X, Uniform w := by
  obtain ⟨Y,sub,a⟩ := minimal_space h
  obtain ⟨w,hw⟩ := a.1.1
  exact ⟨w,sub hw,minimal_uniform a hw⟩

#print axioms minimal_uniform
#print axioms select_uniform
end
end SigmaExtension

/-! Extract a uniformly recurrent list of labels occurring arbitrarily late, with a prescribed condition at each time. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [CompactSpace A]
variable {w v : ℕ → A} {i j l : ℕ}

def Occurs (P : ℕ → A → Prop) (k : ℕ) (w : ℕ → A) :=
  ∃ a≥ k, ∀ i< k, P (a+i) (w i)

variable {P : ℕ → A → Prop} {k : ℕ}

omit [TopologicalSpace A] [DiscreteTopology A] [CompactSpace A] in
lemma Occurs.shorten (h : Occurs P k w) (le : l≤ k) : Occurs P l w := by
  obtain ⟨a,u,v⟩ := h
  exact ⟨a,le.trans u,fun i hi => v i (hi.trans_le le)⟩

omit [CompactSpace A] in
lemma closed_occurs (P : ℕ → A → Prop) (k : ℕ) : IsClosed {w | Occurs P k w} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro w hw
  refine ⟨_,?_,cylinder_open w 0 k,fun r _ => by rw [zero_add]⟩
  intro v same g
  obtain ⟨a,u,z⟩ := g
  apply hw
  refine ⟨a,u,?_⟩
  intro i hi
  have t : w i=v i := by simpa only [zero_add] using same i hi
  rw [t]
  exact z i hi

theorem limit_word (g : ∀ k, ∃ w, Occurs P k w) :
    ∃ w, Uniform w ∧ ∀ k, Occurs P k w := by
  let E (k : ℕ) := {w | Occurs P k w}
  have dr : Directed (· ⊇ ·) E := by
    intro i j
    exact ⟨max i j,fun _ h => Occurs.shorten h (le_max_left ..),
      fun _ h => Occurs.shorten h (le_max_right ..)⟩
  have ne := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed E dr
    g (fun k => (closed_occurs P k).isCompact) (closed_occurs P)
  have ok : Subshift (⋂ k, E k) := by
    refine ⟨ne,isClosed_iInter (closed_occurs P),?_⟩
    intro w hw n
    apply Set.mem_iInter.mpr
    intro k
    obtain ⟨a,le,e⟩ := Set.mem_iInter.mp hw (n+k)
    refine ⟨a+n,by omega,?_⟩
    intro i hi
    rw [add_assoc]
    exact e (n+i) (by omega)
  obtain ⟨w,h,u⟩ := select_uniform ok
  exact ⟨w,u,Set.mem_iInter.mp h⟩

#print axioms closed_occurs
#print axioms limit_word
end
end SigmaExtension

/-! Normal form and strict growth from the same author's R2.H2.R1 reduction. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/262203 by SeokhunEom.
open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat
theorem odd_pow_same {m a e : ℕ} (h : a ^ 2 ≡ 1 [MOD m]) (he : Odd e) :
    a ^ e ≡ a [MOD m] := by
  obtain ⟨t, rfl⟩ := he
  rw [pow_succ, pow_mul]
  simpa using (h.pow t).mul_right a

theorem prime_residue {n p : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hp : p.Prime) (he : Odd (n.factorization p)) : p % 12 = 1 := by
  have hf := ha _ _ (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    ((Nat.coprime_ordCompl hp hn).pow_left (n.factorization p))
  change p ^ (n.factorization p) % 12 ∈ ({0, 1, 4, 9} : Finset ℕ) at hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  have ht : p % 3 ≠ 2 := by
    intro h
    have hs : p ^ 2 ≡ 1 [MOD 3] := by
      change p ^ 2 % 3 = 1
      rw [pow_two, Nat.mul_mod, h]
    have hpow := odd_pow_same hs he
    change p ^ (n.factorization p) % 3 = p % 3 at hpow
    omega
  have hq : p % 4 ≠ 3 := by
    intro h
    have hs : p ^ 2 ≡ 1 [MOD 4] := by
      change p ^ 2 % 4 = 1
      rw [pow_two, Nat.mul_mod, h]
    have hpow := odd_pow_same hs he
    change p ^ (n.factorization p) % 4 = p % 4 at hpow
    omega
  have hodd := hp.eq_two_or_odd
  by_cases h3 : 3 ∣ p
  · have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
    omega
  · omega

private theorem sigma_pow_mod {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) (e : ℕ) :
    σ 1 (p ^ e) ≡ e + 1 [MOD 4] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ 4).mp
  rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
  have hcast : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4, h]; rfl
  simp [hcast]

private theorem sigma_split {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    σ 1 n = σ 1 (p ^ n.factorization p) * σ 1 (ordCompl[p] n) := by
  have hc := (Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)
  exact (congrArg (fun x => σ 1 x) (Nat.ordProj_mul_ordCompl_eq_self n p).symm).trans
    (isMultiplicative_sigma.map_mul_of_coprime hc)

private theorem four_not_dvd {n : ℕ} (hn : n ≠ 0)
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) :
    ¬ 4 ∣ σ 1 n := by
  have h := hnxt (σ 1 n - 1) 1 (by simp) (by simp)
  have := sigma_pos 1 n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem exponent_residue {n p : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) (hp : p.Prime) (he : Odd (n.factorization p)) :
    n.factorization p % 4 = 1 := by
  have h := prime_residue hn ha hp he
  have hs := sigma_pow_mod hp (by omega) (n.factorization p)
  change σ 1 (p ^ n.factorization p) % 4 = (n.factorization p + 1) % 4 at hs
  have hnd : ¬ 4 ∣ σ 1 (p ^ n.factorization p) := by
    intro h4
    apply four_not_dvd hn hnxt
    rw [sigma_split hn hp]
    exact dvd_mul_of_dvd_left h4 _
  obtain ⟨t, ht⟩ := he
  omega

private theorem even_sigma_power {n p : ℕ} (hp : p.Prime) (h : p % 12 = 1)
    (he : Odd (n.factorization p)) : 2 ∣ σ 1 (p ^ n.factorization p) := by
  have hs := sigma_pow_mod hp (by omega) (n.factorization p)
  change σ 1 (p ^ n.factorization p) % 4 = (n.factorization p + 1) % 4 at hs
  rcases he with ⟨t, ht⟩
  omega

theorem unique_odd_exponent {n p q : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) (hp : p.Prime) (hq : q.Prime)
    (hep : Odd (n.factorization p)) (heq : Odd (n.factorization q)) : p = q := by
  by_contra hpq
  have ep := even_sigma_power hp (prime_residue hn ha hp hep) hep
  have hfac : (ordCompl[p] n).factorization q = n.factorization q := by
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (Ne.symm hpq)]
  have eq := even_sigma_power (n := ordCompl[p] n) hq (prime_residue hn ha hq heq) (hfac ▸ heq)
  have ec : 2 ∣ σ 1 (ordCompl[p] n) := by
    rw [sigma_split (Nat.ordCompl_pos p hn).ne' hq]
    exact dvd_mul_of_dvd_left eq _
  apply four_not_dvd hn hnxt
  rw [sigma_split hn hp]
  exact Nat.mul_dvd_mul ep ec

private theorem square_of_even_factors {m : ℕ} (hm : m ≠ 0)
    (he : ∀ q ∈ m.primeFactors, Even (m.factorization q)) : IsSquare m := by
  use ∏ q ∈ m.primeFactors, q ^ (m.factorization q / 2)
  rw [← pow_two, ← Finset.prod_pow]
  have prod : (∏ q ∈ m.primeFactors, q ^ m.factorization q) = m :=
    Nat.prod_factorization_pow_eq_self hm
  refine prod.symm.trans (Finset.prod_congr rfl ?_)
  intro q hq
  rw [← pow_mul]
  obtain ⟨j, hj⟩ := he q hq
  congr 1
  omega

theorem no_three {n : ℕ} (hn : n ≠ 0)
    (next : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) : ¬ 3 ∣ σ 1 n := by
  have h := next (σ 1 n - 1) 1 (by simp) (by simp)
  have := sigma_pos 1 n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem normal_form {n : ℕ} (hn : n ≠ 0)
    (a : ∀ c d : ℕ, n = c * d → c.Coprime d → c % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (b : ∀ c d : ℕ, σ 1 n - 1 = c * d → c.Coprime d → c % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (ns : ¬ IsSquare n) :
    ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧ (e % 12 = 1 ∨ e % 12 = 9) ∧
      p.Coprime u ∧ n = p^e * u^2 ∧ n.factorization p = e ∧ Odd e := by
  obtain ⟨p, hp, he⟩ : ∃ p ∈ n.primeFactors, Odd (n.factorization p) := by
    by_contra! h
    exact ns (square_of_even_factors hn fun p hp => Nat.not_odd_iff_even.mp (h p hp))
  have pr := Nat.prime_of_mem_primeFactors hp
  have res := prime_residue hn a pr he
  have four := exponent_residue hn a b pr he
  have three : n.factorization p % 3 ≠ 2 := by
    intro bad
    have z : (σ 1 (p^n.factorization p) : ZMod 3) = 0 := by
      have one : (p : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod p 3, show p % 3 = 1 by omega]
        rfl
      have div : 3 ∣ n.factorization p + 1 := by omega
      rw [sigma_one_apply_prime_pow pr, Nat.cast_sum]
      simpa [one] using (ZMod.natCast_eq_zero_iff ..).mpr div
    apply no_three hn b
    rw [sigma_split hn pr]
    exact dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff ..).mp z) _
  have sq : IsSquare (ordCompl[p] n) := by
    apply square_of_even_factors (Nat.ordCompl_pos p hn).ne'
    intro q hq
    have ne : q ≠ p := by
      rintro rfl
      exact pr.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl pr hn)
        (Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne ne]
    exact Nat.not_odd_iff_even.mp fun h =>
      ne (unique_odd_exponent hn a b (Nat.prime_of_mem_primeFactors hq) pr h he)
  obtain ⟨u, hu⟩ := sq
  have cop := Nat.coprime_ordCompl pr hn
  rw [hu] at cop
  refine ⟨p, n.factorization p, u, pr, res, by omega, Nat.Coprime.of_dvd_right (dvd_mul_right u u) cop, ?_, rfl, he⟩
  rw [pow_two, ← hu]
  exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm

theorem strict_step {n : ℕ} (hn : 1 < n) (comp : ¬ n.Prime) : n < σ 1 n - 1 := by
  obtain ⟨d, hd, h1, h2⟩ := Nat.exists_dvd_of_not_prime2 hn comp
  have hs : ({1,d,n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, hd, show n ≠ 0 by omega]
  have gain := Finset.sum_le_sum_of_subset (f := id) hs
  simp [show 1 ≠ d by omega, show 1 ≠ n by omega, h2.ne, ← sigma_one_apply] at gain
  omega

#print axioms normal_form
#print axioms no_three
#print axioms strict_step
end
end SigmaExtension

/-! The labels are intrinsic to cubefree nonsquares. Each is the square of the quotient by the radical. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}

def Allowed (n : ℕ) := ∀ a b : ℕ, n=a*b → a.Coprime b →
  a%12∈({0,1,4,9} : Finset ℕ)

def rad (n : ℕ) := UniqueFactorizationMonoid.radical n

def cubeFree (n : ℕ) := ∀ q : ℕ, n.factorization q≤2
def rootOf (n : ℕ) := n / rad n
def primeOf (n : ℕ) := n / (rootOf n)^2

lemma split_rad {a b : ℕ} (pr : a.Prime) (sq : Squarefree b) (co : a.Coprime b) :
    rad (a*b^2)=a*b ∧ (a*b^2).primeFactors.card=b.primeFactors.card+1 := by
  have z : a.primeFactors={a} := by
    simpa using Nat.primeFactors_prime_pow (by decide : 1≠0) pr
  have e : a ∉ b.primeFactors := fun h =>
    pr.coprime_iff_not_dvd.mp co (Nat.dvd_of_mem_primeFactors h)
  rw [rad,Nat.radical_eq_prod_primeFactors,
    Nat.primeFactors_mul pr.ne_zero (pow_ne_zero _ sq.ne_zero),
    Nat.primeFactors_pow _ (by decide : 2≠0),z,singleton_union,
    prod_insert e,Nat.prod_primeFactors_of_squarefree sq,card_insert_of_notMem e]
  exact ⟨rfl,rfl⟩

structure Normal (n : ℕ) : Prop where
  pr : (primeOf n).Prime
  rem : primeOf n%3=1
  sq : Squarefree (rootOf n)
  co : (primeOf n).Coprime (rootOf n)
  eq : rootOf n^2*primeOf n=n
  num : n.primeFactors.card=(rootOf n).primeFactors.card+1

lemma normal (hn : 0< n) (a : Allowed n) (b : Allowed (σ 1 n-1))
    (ns : ¬ IsSquare n) (cf : cubeFree n) : Normal n := by
  obtain ⟨p,e,v,pr,rem,_,co,eq,hp,eo⟩ := normal_form hn.ne' a b ns
  have le := cf p
  have one : e=1 := by obtain ⟨w,ew⟩ := eo; omega
  rw [one,pow_one] at eq
  have vp : v≠0 := by intro h; simp [h] at eq; omega
  have sq : Squarefree v := by
    apply (Nat.squarefree_iff_factorization_le_one vp).mpr
    intro q
    have dvd : v^2∣n := eq ▸ dvd_mul_left _ _
    have vq := (Nat.factorization_le_iff_dvd (pow_ne_zero _ vp) hn.ne').mpr dvd q
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at vq
    have := cf q
    omega
  obtain ⟨r,num⟩ := split_rad pr sq co
  have base : rootOf n=v := by
    rw [rootOf,eq,r]
    exact Nat.div_eq_of_eq_mul_left (mul_pos pr.pos (Nat.pos_of_ne_zero vp)) (by ring)
  have top : primeOf n=p := by
    rw [primeOf,base]
    exact Nat.div_eq_of_eq_mul_left (pow_pos (Nat.pos_of_ne_zero vp) _) eq
  constructor
  · rwa [top]
  · rw [top]
    omega
  · rwa [base]
  · rwa [top,base]
  · rw [base,top,eq,mul_comm]
  · rwa [base,eq]

def cofactor (n : ℕ) := rootOf n ^ 2

lemma Normal.clean (h : Normal n) (a : Allowed (σ 1 n-1)) (hn : 0< n) :
    ¬3 ∣ σ 1 (cofactor n) := by
  intro g
  apply no_three hn.ne' a
  rw [←h.eq,isMultiplicative_sigma.map_mul_of_coprime (h.co.symm.pow_left 2)]
  exact dvd_mul_of_dvd_left g _

lemma Normal.parts (h : Normal n) (np : ¬ n.Prime) :
    1< cofactor n ∧ (cofactor n).Coprime (primeOf n) ∧ n=cofactor n*primeOf n := by
  refine ⟨?_,h.co.symm.pow_left 2,h.eq.symm⟩
  have hp : 0< cofactor n := pow_pos (Nat.pos_of_ne_zero h.sq.ne_zero) 2
  by_contra! le
  have eq : cofactor n*primeOf n=n := h.eq
  rw [show cofactor n=1 by omega,one_mul] at eq
  exact np (eq ▸ h.pr)

#print axioms normal
#print axioms Normal.clean
#print axioms Normal.parts
end
end SigmaExtension

/-! A bounded label on each nonsquare cubefree row and a uniformly recurrent limiting word. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}

def Good (B n : ℕ) := ¬ IsSquare n ∧ cubeFree n ∧ cofactor n≤ B

def Copies (x : ℕ → ℕ) (B : ℕ) (c : ℕ → ℕ) :=
  ∀ k : ℕ, ∃ a≥ k, ∀ i< k, Good B (x (a+i)) ∧ cofactor (x (a+i))=c i

def Often (x : ℕ → ℕ) (B : ℕ) :=
  ∀ k : ℕ, ∃ a≥ k, ∀ i< k, Good B (x (a+i))

lemma Often.word (h : Often x B) : ∃ c, Uniform c ∧ Copies x B c := by
  let P (i : ℕ) (r : Fin (B+1)) := Good B (x i) ∧ cofactor (x i)=r.val
  have g (k : ℕ) : ∃ w, Occurs P k w := by
    obtain ⟨a,e,f⟩ := h k
    let w (i : ℕ) : Fin (B+1) := ⟨min (cofactor (x (a+i))) B,Nat.lt_succ_of_le (min_le_right ..)⟩
    exact ⟨w,a,e,fun i hi => ⟨f i hi,(min_eq_left (f i hi).2.2).symm⟩⟩
  obtain ⟨w,u,v⟩ := limit_word g
  refine ⟨fun i => (w i).val,?_,v⟩
  intro i l
  obtain ⟨R,t⟩ := u i l
  refine ⟨R,?_⟩
  intro j
  obtain ⟨m,le,e⟩ := t j
  exact ⟨m,le,fun r hr => congrArg Fin.val (e r hr)⟩

structure Orbit (x : ℕ → ℕ) : Prop where
  pos : ∀ i, 1< x i
  no : ∀ i, ¬ (x i).Prime
  ok : ∀ i, Allowed (x i)
  step : ∀ i, x (i+1)=σ 1 (x i)-1

lemma Orbit.increasing (h : Orbit x) : StrictMono x := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [h.step]
  exact strict_step (h.pos i) (h.no i)

lemma Orbit.next (h : Orbit x) (i : ℕ) : Allowed (σ 1 (x i)-1) := by
  rw [←h.step]
  exact h.ok _

lemma Orbit.normal (h : Orbit x) (a : Good B (x i)) : Normal (x i) :=
  SigmaExtension.normal (Nat.zero_lt_of_lt (h.pos i)) (h.ok i) (h.next i) a.1 a.2.1

#print axioms Often.word
#print axioms Orbit.normal
end
end SigmaExtension

/-! The early factors of a limiting word are realized by actual orbit segments with arbitrarily large primes. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}

lemma Copies.properties (h : Copies x B c) (o : Orbit x) :
    Regular c ∧ Bounded c B ∧ ∀ i, 1< c i := by
  have all (i) : (∃ u, Squarefree u ∧ c i=u^2) ∧ ¬3 ∣ σ 1 (c i) ∧ 1< c i ∧ c i≤ B := by
    obtain ⟨a,_,z⟩ := h (i+1)
    obtain ⟨g,e⟩ := z i (by omega)
    have r := o.normal g
    rw [←e]
    exact ⟨⟨_,r.sq,rfl⟩,r.clean (o.next _) (Nat.zero_lt_of_lt (o.pos _)),
      (r.parts (o.no _)).1,g.2.2⟩
  exact ⟨fun i => ⟨(all i).1,(all i).2.1⟩,fun i => ⟨Nat.zero_lt_of_lt (all i).2.2.1,
    (all i).2.2.2⟩,fun i => (all i).2.2.1⟩

lemma Copies.admits (h : Copies x B c) (o : Orbit x) : Admits c := by
  intro k R
  obtain ⟨a,lo,t⟩ := h (k+B*R+1)
  refine ⟨fun i => x (a+i),fun i => primeOf (x (a+i)),?_⟩
  intro i hi
  obtain ⟨g,e⟩ := t i (by omega)
  have r := o.normal g
  obtain ⟨_,co,w⟩ := r.parts (o.no _)
  rw [←e]
  refine ⟨w,r.pr,?_,co,?_⟩
  · by_contra! le
    have b := Nat.mul_le_mul g.2.2 le
    rw [←w] at b
    have rise : a+i≤ x (a+i) := o.increasing.id_le (a+i)
    exact (show B*R< a+i by omega).not_ge (rise.trans b)
  · dsimp only
    rw [←add_assoc,o.step,Nat.sub_add_cancel (sigma_pos 1 _ (Nat.zero_lt_of_lt (o.pos _)).ne')]

#print axioms Copies.properties
#print axioms Copies.admits
end
end SigmaExtension

/-! Relations on every finite factor, including both endpoints of a composed affine map. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}

lemma Clean.both (h : Clean c) (i j k l : ℕ) :
    (bottom c i k).Coprime (topCoeff c j l) := by
  induction k with
  | zero => exact Nat.coprime_one_left _
  | succ k ih => exact ih.mul_left (h.top _ _ _)

lemma Bounded.prod_pos (b : Bounded c B) (i k : ℕ) : 0< bottom c i k ∧ 0< topCoeff c i k := by
  induction k with
  | zero => exact ⟨one_pos,one_pos⟩
  | succ k ih =>
    exact ⟨Nat.mul_pos ih.1 (b _).1,Nat.mul_pos ih.2 (sigma_pos 1 _ (b _).1.ne')⟩

lemma Admits.patch (h : Admits c) (b : Bounded c B) (N R : ℕ) :
    ∃ x q : ℕ → ℕ, (∀ i≤ N, x i=c i*q i ∧ (q i).Prime ∧ R< q i) ∧
      ∀ i k, i+k≤ N → bottom c i k*x (i+k)=topCoeff c i k*x i+bias c i k := by
  obtain ⟨x,q,t⟩ := h (N+1) R
  refine ⟨x,q,?_,?_⟩
  · intro i hi
    obtain ⟨e,z,a,_⟩ := t i (by omega)
    exact ⟨e,z,a⟩
  intro i k le
  apply composed (R:=ℕ) (c:=c) (y:=x)
  intro r hr
  obtain ⟨e,z,_,co,g⟩ := t (i+r) (by omega)
  simpa using ordinary (b _).1 z co e g

lemma gcd_sum {a b d : ℕ} (h : d∣a+b) : a.gcd d=b.gcd d := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((Nat.dvd_add_iff_right (Nat.gcd_dvd_left a d)).mpr ((Nat.gcd_dvd_right a d).trans h)) (Nat.gcd_dvd_right a d)
  exact Nat.dvd_gcd ((Nat.dvd_add_iff_left (Nat.gcd_dvd_left b d)).mpr ((Nat.gcd_dvd_right b d).trans h)) (Nat.gcd_dvd_right b d)

lemma Admits.content (h : Admits c) (b : Bounded c B) (clean : Clean c) (i k : ℕ) :
    (bias c i (k+1)).gcd (bottom c i (k+1))=c i ∧
    (bias c i (k+1)).Coprime (topCoeff c i (k+1)) := by
  let D := bottom c i (k+1)
  let A := topCoeff c i (k+1)
  have cop := clean.both i i (k+1) (k+1)
  obtain ⟨dp,ap⟩ := b.prod_pos i (k+1)
  obtain ⟨x,q,r,t⟩ := h.patch b (i+(k+1)) (D+A)
  have eq := t i (k+1) le_rfl
  obtain ⟨e,pr,large⟩ := r i (by omega)
  obtain ⟨f,pf,big⟩ := r (i+(k+1)) le_rfl
  have xD : (q i).Coprime D :=
    pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt dp ((Nat.le_add_right D A).trans_lt large))
  have yA : (q (i+(k+1))).Coprime A :=
    pf.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ap ((Nat.le_add_left A D).trans_lt big))
  have fin : (x (i+(k+1))).Coprime A := f ▸ (clean.top _ _ _).mul_left yA
  constructor
  · have t0 : (topCoeff c i (k+1)*x i).gcd D=(bias c i (k+1)).gcd D := by
      exact gcd_sum (show D∣topCoeff c i (k+1)*x i+bias c i (k+1) by rw [←eq];exact dvd_mul_right ..)
    rw [cop.symm.gcd_mul_left_cancel,e,xD.gcd_mul_right_cancel,Nat.gcd_eq_left (starts c i k).1] at t0
    exact t0.symm
  · rw [Nat.coprime_iff_gcd_eq_one,←Nat.gcd_add_mul_left_left _ _ (x i),add_comm,←eq]
    exact (cop.mul_left fin).gcd_eq_one

#print axioms Clean.both
#print axioms Admits.patch
#print axioms Admits.content
end
end SigmaExtension

/-! Concatenated copies of the same nonempty word obey a single affine recursion. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}


lemma Match.parameters (e : Match c i j d) :
    bottom c i d=bottom c j d ∧ topCoeff c i d=topCoeff c j d ∧ bias c i d=bias c j d := by
  induction d with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ d ih =>
    obtain ⟨a,b,r⟩ := ih (e.mono (by omega))
    simp only [bottom,topCoeff,bias,a,b,r,e d (by omega),and_true]

def Repeat (c : ℕ → ℕ) (i d m : ℕ) := ∀ r≤ m, Match c (i+r*d) i d

lemma repeat_of_period (e : ∀ j,c (j+d)=c j) (i m : ℕ) : Repeat c i d m := by
  intro r hr t _
  clear hr
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.succ_mul,←add_assoc,add_right_comm _ d,e,ih]

lemma Admits.power (h : Admits c) (b : Bounded c B) (e : Repeat c i d m) (hd : 0< d) (R : ℕ) :
    ∃ q : ℕ → ℕ, (∀ r≤ m, (q r).Prime ∧ R< q r) ∧
      ∀ r< m, bottom c i d*(c i*q (r+1))=topCoeff c i d*(c i*q r)+bias c i d := by
  obtain ⟨x,q,t,f⟩ := h.patch b (i+m*d) R
  have row (r) (hr : r≤ m) :
      x (i+r*d)=c i*q (i+r*d) ∧ (q (i+r*d)).Prime ∧ R< q (i+r*d) := by
    have r0 := t (i+r*d) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) i)
    have letter : c (i+r*d)=c i := e r hr 0 hd
    rwa [letter] at r0
  refine ⟨fun r => q (i+r*d),fun r hr => (row r hr).2,?_⟩
  intro r hr
  obtain ⟨a,z,w⟩ := (e r hr.le).parameters
  have le : i+r*d+d≤ i+m*d := by
    rw [add_assoc,←Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _
  have g := f (i+r*d) d le
  rwa [a,z,w,(row r hr.le).1,add_assoc,←Nat.succ_mul,(row (r+1) hr).1] at g

#print axioms Match.parameters
#print axioms repeat_of_period
#print axioms Admits.power
end
end SigmaExtension

/-! A translation of prime order cannot avoid zero on a full cycle. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}


lemma translations [Fact p.Prime] (z : ℕ → ZMod p) (t : ZMod p)
    (rec : ∀ i< p-1, z (i+1)=z i+t) (nz : ∀ i≤ p-1,z i≠0) : t=0 := by
  by_contra no
  have walk (i : ℕ) (le : i≤ p-1) : z i=z 0+(i : ZMod p)*t := by
    induction i with
    | zero => simp
    | succ i ih => rw [rec i le,ih (by omega),Nat.cast_succ];ring
  let j : ZMod p := -z 0/t
  have le : j.val≤ p-1 := Nat.le_sub_one_of_lt (ZMod.val_lt j)
  apply nz _ le
  rw [walk _ le,ZMod.natCast_zmod_val]
  exact (congrArg (fun a => z 0+a) (div_mul_cancel₀ (-z 0) no)).trans (add_neg_cancel _)

lemma zero_bias {A D E C : ℕ} (co : D.Coprime A) (dv : C∣D) (pp : p.Prime)
    (eq : D ≡ A [MOD p]) (q : ℕ → ℕ) (rows : ∀ r≤ p-1, (q r).Prime ∧ p< q r)
    (rec : ∀ r< p-1, D*(C*q (r+1))=A*(C*q r)+E) : p∣E := by
  have : Fact p.Prime := ⟨pp⟩
  have e : (D : ZMod p)=(A : ZMod p) := (ZMod.natCast_eq_natCast_iff ..).mpr eq
  have good : ¬p∣D := by
    intro g
    have gg := Nat.modEq_zero_iff_dvd.mp (eq.symm.trans (Nat.modEq_zero_iff_dvd.mpr g))
    exact pp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd g gg)
  let z (i : ℕ) : ZMod p := D*(C*(q i : ZMod p))
  apply (ZMod.natCast_eq_zero_iff ..).mp
  apply translations z
  · intro r hr
    have x := congrArg (fun n : ℕ => (n : ZMod p)) (rec r hr)
    dsimp [z]
    simp only [Nat.cast_mul,Nat.cast_add,e] at x ⊢
    exact x
  intro r hr
  apply mul_ne_zero (mt (ZMod.natCast_eq_zero_iff ..).mp good)
  apply mul_ne_zero (mt (ZMod.natCast_eq_zero_iff ..).mp (fun g => good (g.trans dv)))
  obtain ⟨pr,big⟩ := rows r hr
  intro g
  have a := (Nat.dvd_prime pr).mp ((ZMod.natCast_eq_zero_iff ..).mp g)
  have := pp.one_lt
  omega

#print axioms translations
#print axioms zero_bias
end
end SigmaExtension

/-! A finite forbidden-power test and its consequence for every cyclic rotation of a period. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}


lemma sigma_ge {x : ℕ} (hx : 1 < x) : x+1 ≤ σ 1 x := by
  have sub : ({x,1} : Finset ℕ) ⊆ x.divisors := by
    simp [Finset.insert_subset_iff,Nat.mem_divisors,show x≠0 by omega]
  have h := Finset.sum_le_sum_of_subset (f:=id) sub
  simpa [hx.ne',←sigma_one_apply] using h


lemma top_gt (b : Bounded c B) (gt : ∀ i,1< c i) (i : ℕ) (pos : 0< d) :
    bottom c i d< topCoeff c i d := by
  induction d with
  | zero => omega
  | succ d ih =>
    have le : bottom c i d≤ topCoeff c i d := by
      cases d with
      | zero => exact le_rfl
      | succ d => exact (ih (by omega)).le
    rw [bottom,topCoeff]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ le)
      (Nat.mul_lt_mul_of_pos_left (sigma_ge (gt _)) (b.prod_pos i d).2)

theorem Admits.power_test (h : Admits c) (b : Bounded c B) (clean : Clean c)
    (gt : ∀ i,1< c i) (hd : 0< d) (pp : p.Prime) (e : Repeat c i d (p-1))
    (dv : p∣topCoeff c i d-bottom c i d) : p∣bias c i d := by
  obtain ⟨q,rows,rec⟩ := h.power b e hd p
  have start : c i∣bottom c i d := by
    cases d with
    | zero => omega
    | succ d => exact (starts ..).1
  exact zero_bias (clean.both i i d d) start pp
    ((Nat.modEq_iff_dvd' (top_gt b gt i hd).le).mpr dv) q rows rec

theorem Admits.period_test (h : Admits c) (b : Bounded c B) (clean : Clean c)
    (gt : ∀ i,1< c i) (hd : 0< d) (period : ∀ j,c (j+d)=c j) (i : ℕ) :
    rad (topCoeff c i d-bottom c i d)∣bias c i d := by
  by_cases z : bias c i d=0
  · rw [z]; exact dvd_zero _
  apply (Nat.radical_dvd_iff z).mpr
  intro p hp
  obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨pp,h.power_test b clean gt hd pp
    (repeat_of_period period i (p-1)) dv,z⟩

#print axioms top_gt
#print axioms Admits.power_test
#print axioms Admits.period_test
end
end SigmaExtension

/-! The terminal cofactor also divides the left side of the composed equation. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}


lemma Admits.ends (h : Admits c) (b : Bounded c B) (clean : Clean c) (i k : ℕ) :
    (bias c i (k+1)).gcd (bottom c i (k+2))=c i := by
  let D := bottom c i (k+2)
  have cop := clean.both i i (k+2) (k+1)
  obtain ⟨x,q,r,t⟩ := h.patch b (i+(k+1)) D
  have eq := t i (k+1) le_rfl
  obtain ⟨e,pr,large⟩ := r i (by omega)
  have xD : (q i).Coprime D := pr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (b.prod_pos i (k+2)).1 large)
  have t0 : (topCoeff c i (k+1)*x i).gcd D=(bias c i (k+1)).gcd D := by
    apply gcd_sum
    rw [←eq,(r _ le_rfl).1,←mul_assoc]
    exact dvd_mul_right ..
  rw [cop.symm.gcd_mul_left_cancel,e,xD.gcd_mul_right_cancel,Nat.gcd_eq_left (starts c i (k+1)).1] at t0
  exact t0.symm

lemma Admits.neighbor (h : Admits c) (b : Bounded c B) (clean : Clean c) (i : ℕ) :
    (σ 1 (c i)-1).Coprime (c (i+1)) := by
  have e := h.ends b clean i 0
  simp only [bottom,bias,price,one_mul,mul_zero,zero_add,Nat.gcd_mul_left] at e
  apply Nat.eq_of_mul_eq_mul_left (b i).1
  rw [mul_one]
  exact e

lemma Admits.no_pair (h : Admits c) (b : Bounded c B) (clean : Clean c)
    (pr : p.Prime) (eq : c i=p^2) : ¬p∣c (i+1) := by
  have g := h.neighbor b clean i
  rw [eq,phi3_sigma pr,phi3,Nat.add_sub_cancel] at g
  intro dv
  exact pr.not_dvd_one (g.gcd_eq_one ▸ Nat.dvd_gcd
    (dvd_add (dvd_pow (dvd_refl p) (by decide : 2≠0)) (dvd_refl p)) dv)

theorem Admits.disconnect (h : Admits c) (b : Bounded c B) (u : Uniform c)
    (clean : Clean c) (pr : p.Prime) (eq : c i=p^2) : ∃ l, ¬ConnectedAt c l := by
  by_contra! conn
  apply h.no_pair b clean pr eq
  rw [constant h b u clean conn (i+1),←constant h b u clean conn i,eq]
  exact dvd_pow (dvd_refl p) (by decide)

#print axioms Admits.ends
#print axioms Admits.neighbor
#print axioms Admits.no_pair
#print axioms Admits.disconnect
end
end SigmaExtension

/-! Consequences for every template that occurs arbitrarily far along a nonsquare cubefree portion of the orbit. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}


structure Restrictions (c : ℕ → ℕ) (B : ℕ) : Prop where
  admits : Admits c
  bounded : Bounded c B
  gt : ∀ i,1< c i
  regular : Regular c
  coeff : ∀ i k,
    (bias c i (k+1)).gcd (bottom c i (k+2))=c i ∧
    (bias c i (k+1)).Coprime (topCoeff c i (k+1))
  next : ∀ i,(σ 1 (c i)-1).Coprime (c (i+1))
  test : ∀ i d p : ℕ, 0< d → p.Prime → Repeat c i d (p-1) →
    p∣topCoeff c i d-bottom c i d → p∣bias c i d
  split : ∀ i p : ℕ, p.Prime → c i=p^2 → ∃ l, ¬ConnectedAt c l
  alternatives : (∀ l, ∃ t≥ l, ¬ConnectedAt c t) ∨
    ∃ d, 0< d ∧ (∀ j,c (j+d)=c j) ∧ ∀ i, rad (topCoeff c i d-bottom c i d)∣bias c i d

lemma Copies.restrict (e : Copies x B c) (o : Orbit x) (u : Uniform c) : Restrictions c B := by
  obtain ⟨r,b,gt⟩ := e.properties o
  have h := e.admits o
  refine ⟨h,b,gt,r,fun i k => ⟨h.ends b r.clean i k,(h.content b r.clean i k).2⟩,
    h.neighbor b r.clean,fun _ _ _ => h.power_test b r.clean gt,
    fun _ _ => h.disconnect b u r.clean,?_⟩
  by_cases a : ∀ l, ∃ t≥ l, ¬ConnectedAt c t
  · exact Or.inl a
  push Not at a
  obtain ⟨l,good⟩ := a
  obtain ⟨d,hd,v⟩ := regular_period h b u r good
  exact Or.inr ⟨d,hd,v,h.period_test b r.clean gt hd v⟩

def Gaps (x : ℕ → ℕ) (B : ℕ) := ∃ K, 0< K ∧ ∀ a, ∃ i< K, ¬Good B (x (a+i))

lemma gaps (h : ¬Often x B) : Gaps x B := by
  unfold Often at h
  push Not at h
  obtain ⟨k,z⟩ := h
  refine ⟨2*k+1,by omega,?_⟩
  intro a
  obtain ⟨i,lt,w⟩ := z (a+k) (by omega)
  exact ⟨k+i,by omega,by rwa [←add_assoc]⟩

theorem Orbit.restrictions (o : Orbit x) (B : ℕ) :
    Gaps x B ∨ ∃ c, Uniform c ∧ Copies x B c ∧ Restrictions c B := by
  by_cases h : Often x B
  · obtain ⟨c,u,e⟩ := h.word
    exact Or.inr ⟨c,u,e,e.restrict o u⟩
  exact Or.inl (gaps h)

#print axioms Copies.restrict
#print axioms gaps
#print axioms Orbit.restrictions
end
end SigmaExtension

/-! Necessary conditions in the exact unitary-divisor setting of R2.H2. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}


theorem direct (n : ℕ) (hn : 1< n)
    (ok : ∀ i a b : ℕ, (fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i, Squarefree (x i)) ∨
    (∀ B, (Gaps x B ∨ ∃ c, Uniform c ∧ Copies x B c ∧ Restrictions c B) ∧
      ∀ c, Uniform c → Copies x B c → Restrictions c B) := by
  intro x
  by_cases done : ∃ i, Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1< x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  exact Or.inr fun B => ⟨o.restrictions B,fun _ u e => e.restrict o u⟩

#print axioms direct
end
end SigmaExtension
