import SigmaAlphabetRulesPaper
import SigmaGullPaper

/-! A precise description of the three-letter case under small prefix denominator bounds. -/

/-! A letter with a nonintegral slope has a positive cost at some small prime. -/

namespace SigmaAlphabetCosts
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern SigmaAlphabetRules SigmaGull
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {w u' v' : ℕ}

def fee (p a : ℕ) : ℤ :=
  (a.factorization p : ℤ) - ((σ 1 a).factorization p : ℤ)

lemma letter (c : ℕ → ℕ) (i p : ℕ) : height c p i 1=fee p (c i) := by
  simp [height,bottom,topCoeff,fee]

lemma add_one (t : Walk c x) (p i : ℕ) :
    height c p 0 (i+1) = height c p 0 i+fee p (c i) := by
  rw [height_add t,letter]

lemma positive (g : 0 < a) (h : ¬a ∣ σ 1 a) : ∃ p,p.Prime ∧ 0 < fee p a := by
  rw [←Nat.factorization_le_iff_dvd g.ne' (sigma_pos 1 a g.ne').ne'] at h
  by_contra! b
  apply h
  intro p
  by_cases r : p.Prime
  · have t := b p r
    unfold fee at t
    omega
  rw [Nat.factorization_eq_zero_of_not_prime a r]
  exact Nat.zero_le _

lemma cost_prime (e : 0 < fee p a) : p ∣ a := by
  unfold fee at e
  by_contra v
  rw [Nat.factorization_eq_zero_of_not_dvd v] at e
  omega

lemma other (h : ¬Sends b a) (g : p.Prime) (e : p ∣ a) : 0 ≤ fee p b := by
  have b' : ¬p ∣ σ 1 b := fun t => h ⟨p,g,t,e⟩
  unfold fee
  rw [Nat.factorization_eq_zero_of_not_dvd b']
  omega

#print axioms fee
#print axioms letter
#print axioms add_one
#print axioms positive
#print axioms cost_prime
#print axioms other
end
end SigmaAlphabetCosts

/-! Count occurrences against the denominator bound of the same prefix. -/

namespace SigmaAlphabetCosts
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern SigmaAlphabetRules SigmaGull
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {w u' v' : ℕ}

def tally (c : ℕ → ℕ) (S : Finset ℕ) (n : ℕ) :=
  ((range n).filter (fun i => c i ∈ S)).card

def Rare (c : ℕ → ℕ) (a : ℕ) :=
  ∃ C : ℕ,∀ n m,den c 0 n ≤ 2^m → count c n a ≤ C*m

def Thin (c : ℕ → ℕ) (S : Finset ℕ) :=
  ∃ C : ℕ,∀ n m,den c 0 n ≤ 2^m → tally c S n ≤ C*m

lemma tally_step (c : ℕ → ℕ) (S : Finset ℕ) (n : ℕ) :
    tally c S (n+1) = tally c S n + (if c n ∈ S then 1 else 0) := by
  by_cases e : c n ∈ S <;> simp [tally,range_add_one,filter_insert,e]

lemma thin (h : ∀ a ∈ S,Rare c a) : Thin c S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,fun n m _ => by simp [tally]⟩
  | @insert a S z ih =>
    obtain ⟨A,p⟩ := h a (mem_insert_self ..)
    obtain ⟨C,q⟩ := ih (fun _ g => h _ (mem_insert_of_mem g))
    refine ⟨A+C,fun n m b => ?_⟩
    have r : tally c (insert a S) n = count c n a+tally c S n := by
      unfold tally count
      rw [←sum_card_fiberwise_eq_card_filter,←sum_card_fiberwise_eq_card_filter
        (range n) S c,Finset.sum_insert z]
    rw [r,Nat.add_mul]
    exact Nat.add_le_add (p n m b) (q n m b)

lemma Rare.missing (g : ¬Appears c a) : Rare c a := by
  refine ⟨0,fun n m _ => ?_⟩
  have t (i) : c i ≠ a := fun e => g ⟨i,e⟩
  simp [count,t]

#print axioms tally
#print axioms Rare
#print axioms Thin
#print axioms tally_step
#print axioms thin
#print axioms Rare.missing
end
end SigmaAlphabetCosts

/-! If all negative contributions at a prime are sparse, every individual positive letter at this prime is sparse. -/

namespace SigmaAlphabetCosts
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern SigmaAlphabetRules SigmaGull
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {w u' v' : ℕ}

lemma debit (u : Rules x c B) (h : 0 < fee p a)
    (s : ∀ i,fee p (c i) < 0 → c i ∈ S) (n : ℕ) :
    (count c n a:ℤ) ≤ height c p 0 n+((B^2:ℕ):ℤ)*tally c S n := by
  induction n with
  | zero => simp [height,count,bottom,topCoeff,tally]
  | succ n ih =>
    rw [count_step,add_one u.path,tally_step,Nat.cast_add,Nat.cast_add,mul_add]
    have t := height_bound u.path u.bound p n 1
    rw [letter,mul_one] at t
    by_cases e : c n=a
    · have v : 0 < fee p (c n) := e.symm ▸ h
      simp only [e, ↓reduceIte,Nat.cast_one] at v ⊢
      have g : (0:ℤ) ≤ ((B^2:ℕ):ℤ)*((if a ∈ S then 1 else 0 : ℕ):ℤ) := by positivity
      omega
    by_cases q : c n ∈ S
    · simp only [e,q, ↓reduceIte,Nat.cast_zero,Nat.cast_one,mul_one]
      omega
    have v : 0 ≤ fee p (c n) := le_of_not_gt (fun t => q (s n t))
    simp only [e,q, ↓reduceIte,Nat.cast_zero,mul_zero]
    omega

lemma charge (u : Rules x c B) (g : p.Prime) (h : 0 < fee p a)
    (s : ∀ i,fee p (c i) < 0 → c i ∈ S) (w : Thin c S) : Rare c a := by
  obtain ⟨C,v⟩ := w
  refine ⟨1+B^2*C,fun n m e => ?_⟩
  have b := debit u h s n
  have z := ceiling u.path g e
  have t := Nat.mul_le_mul_left (B^2) (v n m e)
  rw [Nat.add_mul,one_mul,Nat.mul_assoc]
  omega

#print axioms debit
#print axioms charge
end
end SigmaAlphabetCosts

/-! A finite set with few visits on prefixes of small denominator is absent on arbitrarily long late intervals. -/

namespace SigmaAlphabetCosts
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern SigmaAlphabetRules SigmaGull
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {w u' v' : ℕ}

lemma tally_mono (c : ℕ → ℕ) (S : Finset ℕ) (h : n ≤ m) :
    tally c S n ≤ tally c S m :=
  Finset.card_le_card (filter_subset_filter _ (range_mono h))

lemma tally_lb (g : ∀ i,A ≤ i → ∃ j,j < L ∧ c (i+j) ∈ S) (r : ℕ) :
    r ≤ tally c S (A+L*r) := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    obtain ⟨j,u,h⟩ := g (A+L*r) (by omega)
    have y := ih.trans (tally_mono c S (Nat.le_add_right _ j))
    have t := tally_mono c S
      (show A+L*r+j+1 ≤ A+L*(r+1) by rw [Nat.mul_succ];omega)
    rw [tally_step] at t
    simp only [h, ↓reduceIte] at t
    omega

theorem Thin.gaps (w : Thin c S) (h : Mild c) (A L : ℕ) :
    ∃ i,A ≤ i ∧ ∀ j,j < L → c (i+j) ∉ S := by
  by_contra! g
  obtain ⟨C,v⟩ := w
  obtain ⟨m,e,b⟩ := h (1+L*(C+1)) A
  have l : A+L*((C+1)*m) ≤ (1+L*(C+1))*m := by
    rw [Nat.add_mul 1,one_mul,Nat.mul_assoc]
    omega
  have y := (tally_lb g ((C+1)*m)).trans (v _ _ (b _ l))
  rw [Nat.add_mul,one_mul] at y
  omega

#print axioms tally_mono
#print axioms tally_lb
#print axioms Thin.gaps
end
end SigmaAlphabetCosts

/-! In a bounded alphabet the nonintegral letters cannot all be sparse. -/

namespace SigmaAlphabetCosts
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern SigmaAlphabetRules SigmaGull
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {w u' v' : ℕ}

lemma product (h : ∀ j,j < d → c (i+j) ∣ σ 1 (c (i+j))) :
    bottom c i d ∣ topCoeff c i d := by
  induction d with
  | zero => exact dvd_refl 1
  | succ d ih =>
    rw [topCoeff,bottom]
    exact mul_dvd_mul (ih (fun j e => h j (by omega))) (h d (by omega))

lemma exists_regular (t : Walk c x) (m : ∀ i,c i ∈ S)
    (e : Escape c) (h : Mild c) : ∃ a ∈ S,¬a ∣ σ 1 a ∧ ¬Rare c a := by
  by_contra! q
  let F := S.filter (fun a => ¬a ∣ σ 1 a)
  have s : Thin c F := by
    apply thin
    intro a v
    obtain ⟨u,p⟩ := mem_filter.mp v
    exact q a u p
  obtain ⟨A,L,z⟩ := e 1
  obtain ⟨i,b,w⟩ := s.gaps h A L
  obtain ⟨d,l,g⟩ := z i b
  have y : bottom c i d ∣ topCoeff c i d := by
    apply product
    intro j a
    by_contra p
    exact w j (a.trans_le l) (mem_filter.mpr ⟨m _,p⟩)
  rw [den,Nat.gcd_eq_right y,Nat.div_self (t.bottom_pos i d)] at g
  omega

lemma appears (h : ¬Rare c a) : Appears c a :=
  of_not_not (fun g => h (Rare.missing g))

#print axioms product
#print axioms exists_regular
#print axioms appears
end
end SigmaAlphabetCosts

/-! For each deficient prime of a nonsparse letter, some other nonsparse letter has a surplus at the same prime. -/

namespace SigmaAlphabetCosts
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern SigmaAlphabetRules SigmaGull
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {w u' v' : ℕ}

theorem supplier (t : Rules x c B) (m : ∀ i,c i ∈ S)
    (h : ¬Rare c a) (g : p.Prime) (r : 0 < fee p a) :
    ∃ b ∈ S,¬Rare c b ∧ fee p b < 0 := by
  by_contra! z
  let F := S.filter (fun b => fee p b < 0)
  have v : Thin c F := by
    apply thin
    intro b u
    obtain ⟨w,l⟩ := mem_filter.mp u
    by_contra k
    exact l.not_ge (z b w k)
  exact h (charge t g r (fun i l => mem_filter.mpr ⟨m _,l⟩) v)

theorem receives (t : Rules x c B) (m : ∀ i,c i ∈ S)
    (h : ¬Rare c a) (r : ¬a ∣ σ 1 a) :
    ∃ b ∈ S,¬Rare c b ∧ b ≠ a ∧ Sends b a := by
  obtain ⟨i,e⟩ := appears h
  obtain ⟨p,g,v⟩ := SigmaAlphabetCosts.positive (e ▸ t.path.pos i) r
  obtain ⟨b,u,w,y⟩ := supplier t m h g v
  refine ⟨b,u,w,?_,?_⟩
  · intro z
    rw [z] at y
    omega
  by_contra l
  exact y.not_ge (other l g (cost_prime v))

theorem edge (t : Rules x c B) (m : ∀ i,c i ∈ S) (e : Escape c) (h : Mild c) :
    ∃ a ∈ S,∃ b ∈ S,a ≠ b ∧ ¬Rare c a ∧ ¬Rare c b ∧ Sends b a := by
  obtain ⟨a,v,r,j⟩ := exists_regular t.path m e h
  obtain ⟨b,u,w,l,g⟩ := receives t m j r
  exact ⟨a,v,b,u,l.symm,j,w,g⟩

#print axioms supplier
#print axioms receives
#print axioms edge
end
end SigmaAlphabetCosts

/-! The recurrent deficit forces two distinct labels and an exit through a third label. -/

namespace SigmaAlphabetCosts
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern SigmaAlphabetRules SigmaGull
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {w u' v' : ℕ}

theorem third (t : Rules x c B) (m : ∀ i,c i ∈ S) (e : Escape c) (h : Mild c) :
    ∃ a ∈ S,∃ b ∈ S,∃ w ∈ S,a ≠ b ∧ w ≠ a ∧ w ≠ b ∧
      ¬Rare c a ∧ ¬Rare c b ∧ Sends b a := by
  obtain ⟨a,v,b,u,l,j,z,g⟩ := edge t m e h
  obtain ⟨i,f⟩ := appears z
  obtain ⟨s,_,p,w⟩ := leave t.sep i
  exact ⟨a,v,b,u,c (s+1),m _,l,t.no_edge g (p.trans f),
    fun r => w (r.trans f.symm),j,z,g⟩

theorem minimum (t : Rules x c B) (m : ∀ i,c i ∈ S) (e : Escape c) (h : Mild c) :
    3 ≤ S.card := by
  obtain ⟨a,v,b,u,w,g,l,p,q,_⟩ := third t m e h
  have s : ({w,a,b} : Finset ℕ) ⊆ S := by
    intro j r
    simp only [mem_insert,mem_singleton] at r
    rcases r with rfl|rfl|rfl <;> assumption
  simpa [p,q,l] using Finset.card_le_card s

lemma cover_three (v : S.card ≤ 3) (m : ∀ i,c i ∈ S)
    (r : a ∈ S) (u : b ∈ S) (g : w ∈ S)
    (l : a ≠ b) (p : w ≠ a) (q : w ≠ b) (i : ℕ) : c i=a ∨ c i=b ∨ c i=w := by
  by_contra! h
  have t : ({c i,w,a,b} : Finset ℕ) ⊆ S := by
    intro j z
    simp only [mem_insert,mem_singleton] at z
    rcases z with rfl|rfl|rfl|rfl
    · exact m _
    all_goals assumption
  have z := (Finset.card_le_card t).trans v
  simp [h.1,h.2.1,h.2.2,p,q,l] at z

#print axioms third
#print axioms minimum
#print axioms cover_three
end
end SigmaAlphabetCosts

/-! With three nonintegral letters, exactly one is sparse and the two others send primes in both directions. -/

namespace SigmaAlphabetCosts
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern SigmaAlphabetRules SigmaGull
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {w u' v' : ℕ}

def Nonintegral (c : ℕ → ℕ) := ∀ i,¬c i ∣ σ 1 (c i)

structure Shape (c : ℕ → ℕ) (a b w : ℕ) : Prop where
  cover : ∀ i,c i=a ∨ c i=b ∨ c i=w
  ab : a ≠ b
  wa : w ≠ a
  wb : w ≠ b
  frequent : ¬Rare c a
  common : ¬Rare c b
  sparse : Rare c w
  left : Sends a b
  right : Sends b a

lemma Shape.symm (r : Shape c a b w) : Shape c b a w :=
  ⟨fun i => by rcases r.cover i with h|h|h <;> simp [h],
    r.ab.symm,r.wb,r.wa,r.common,r.frequent,r.sparse,r.right,r.left⟩

lemma source_rare (t : Rules x c B) (m : ∀ i,c i ∈ S) (d : Nonintegral c)
    (s : ∀ j,c j ≠ c i → ¬Sends (c j) (c i)) : Rare c (c i) := by
  by_contra r
  obtain ⟨b,_,h,v,p⟩ := receives t m r (d i)
  obtain ⟨j,e⟩ := appears h
  rw [←e] at v p
  exact s j v p

theorem shape (t : Rules x c B) (v : S.card ≤ 3) (m : ∀ i,c i ∈ S)
    (d : Nonintegral c) (e : Escape c) (h : Mild c) :
    ∃ a b w,Shape c a b w ∧ Appears c w := by
  obtain ⟨i,s⟩ := t.source v m
  have r := source_rare t m d s
  obtain ⟨a,g,b,y,l,f,q,z⟩ := edge t m e h
  have u : c i ≠ a := fun h => f (h ▸ r)
  have k : c i ≠ b := fun h => q (h ▸ r)
  have p := cover_three v m g y (m i) l u k
  refine ⟨a,b,c i,⟨p,l,u,k,f,q,r,?_,z⟩,i,rfl⟩
  obtain ⟨j,e⟩ := appears q
  obtain ⟨w,_,o,t',x⟩ := receives t m q (by rw [←e];exact d j)
  obtain ⟨n,g'⟩ := appears o
  rw [←g'] at t' o x
  rcases (p n).resolve_right (fun v => v.elim t' (fun b => o (b.symm ▸ r))) with a'
  rwa [a'] at x

#print axioms Nonintegral
#print axioms Shape
#print axioms Shape.symm
#print axioms source_rare
#print axioms shape
end
end SigmaAlphabetCosts

/-! Each of the two nonsparse letters must occupy a fixed positive fraction when the prefix denominator is small. -/

namespace SigmaAlphabetCosts
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern SigmaAlphabetRules SigmaGull
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {w u' v' : ℕ}

lemma Shape.total (s : Shape c a b w) (n : ℕ) :
    n = count c n a + count c n b + count c n w := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count_step,count_step c b,count_step c w]
    rcases s.cover n with e|e|e <;>
      simp only [e,s.ab,s.ab.symm,s.wa,s.wa.symm,s.wb,s.wb.symm, ↓reduceIte] <;> omega

lemma Shape.bound (s : Shape c a b w) (t : Rules x c B) (d : Nonintegral c)
    (v : den c 0 n ≤ 2^m) :
    count c n b ≤ m+B^2*(count c n a+count c n w) := by
  obtain ⟨i,e⟩ := appears s.common
  obtain ⟨p,h,r⟩ := SigmaAlphabetCosts.positive (e ▸ t.path.pos i) (e ▸ d i)
  have l (j) (u : fee p (c j) < 0) : c j ∈ ({a,w} : Finset ℕ) := by
    rcases s.cover j with f|f|f
    · simp [f]
    · rw [f] at u
      omega
    simp [f]
  have z := debit t r l n
  have b := ceiling t.path h v
  have y : tally c {a,w} n = count c n a+count c n w := by
    unfold tally count
    rw [←sum_card_fiberwise_eq_card_filter]
    simp [s.wa.symm]
  rw [y] at z
  omega

lemma Shape.many (s : Shape c a b w) (t : Rules x c B) (d : Nonintegral c)
    (h : Mild c) (K : ℕ) :
    ∃ n,K*(count c n w+1) < count c n a := by
  obtain ⟨C,u⟩ := s.sparse
  let R := K*(C+1)
  let H := R+(1+B^2*(R+C))+C+1
  obtain ⟨m,e,v⟩ := h H 0
  let n := H*m
  have y := v n le_rfl
  have g := u n m y
  refine ⟨n,?_⟩
  by_contra! q
  have r : count c n a ≤ R*m := by
    unfold R
    rw [Nat.mul_assoc,Nat.add_mul,one_mul]
    exact q.trans (Nat.mul_le_mul_left _ (by omega))
  have z : count c n b ≤ (1+B^2*(R+C))*m := by
    rw [Nat.add_mul,one_mul,Nat.mul_assoc,Nat.add_mul]
    exact (s.bound t d y).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add r g)) _)
  have b : n = R*m+(1+B^2*(R+C))*m+C*m+m := by unfold n H;ring
  have a := s.total n
  omega

#print axioms Shape.total
#print axioms Shape.bound
#print axioms Shape.many
end
end SigmaAlphabetCosts

/-! Each long list of visits with few opportunities to leave must contain a long constant stretch. -/

namespace SigmaAlphabetCosts
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern SigmaAlphabetRules SigmaGull
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {w u' v' : ℕ}

def Flat (c : ℕ → ℕ) (a i l : ℕ) := ∀ j,j < l → c (i+j)=a

lemma Shape.suffix (s : Shape c a b w) (t : Rules x c B)
    (v : ∀ i,¬Flat c a i (K+1)) (n : ℕ) :
    ∃ i l,n=i+l ∧ Flat c a i l ∧ count c n a ≤ K*count c n w+l := by
  induction n with
  | zero => exact ⟨0,0,rfl,fun _ f => by omega,by simp [count]⟩
  | succ n ih =>
    obtain ⟨i,l,e,f,u⟩ := ih
    have k : l ≤ K := le_of_not_gt (fun h =>
      v i (fun j z => f j (by omega)))
    rw [count_step,count_step c w]
    rcases s.cover n with q|q|q
    · refine ⟨i,l+1,by omega,?_,?_⟩
      · intro j z
        rcases Nat.eq_or_lt_of_le (show j ≤ l by omega) with r|r
        · rwa [r,←e]
        exact f j r
      simp only [q,s.wa.symm, ↓reduceIte,add_zero]
      omega
    · have z : l=0 := by
        by_contra! r
        have y := t.no_edge s.left (f (l-1) (by omega))
        rw [show i+(l-1)+1=n by omega] at y
        exact y q
      refine ⟨n+1,0,rfl,fun _ f => by omega,?_⟩
      simp only [q,s.ab.symm,s.wb.symm, ↓reduceIte,add_zero]
      omega
    refine ⟨n+1,0,rfl,fun _ f => by omega,?_⟩
    simp only [q,s.wa, ↓reduceIte,add_zero,Nat.mul_succ]
    omega

theorem Shape.runs (s : Shape c a b w) (t : Rules x c B) (d : Nonintegral c)
    (h : Mild c) (K : ℕ) : ∃ i,Flat c a i (K+1) := by
  by_contra! v
  obtain ⟨n,e⟩ := s.many t d h K
  obtain ⟨i,l,_,g,u⟩ := s.suffix t v n
  have k : l ≤ K := le_of_not_gt (fun z => v i (fun j p => g j (by omega)))
  rw [Nat.mul_succ] at e
  omega

#print axioms Flat
#print axioms Shape.suffix
#print axioms Shape.runs
end
end SigmaAlphabetCosts

/-! Mutual supply is coefficientwise once both letters can repeat. -/

namespace SigmaAlphabetCosts
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern SigmaAlphabetRules SigmaGull
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {w u' v' : ℕ}

lemma Shape.no_self (s : Shape c a b w) (t : Rules x c B) (d : Nonintegral c)
    (h : Mild c) : ¬Sends a a := by
  obtain ⟨i,r⟩ := s.runs t d h 1
  have e := r 0 (by decide)
  rw [add_zero] at e
  have z := t.avoid i
  rwa [e,r 1 (by decide)] at z

theorem Shape.support (s : Shape c a b w) (t : Rules x c B) (d : Nonintegral c)
    (h : Mild c) (v : p.Prime) (e : p ∣ a) : p ∣ σ 1 b ∧ ¬p ∣ b := by
  have l : ¬p ∣ σ 1 a := fun g => s.no_self t d h ⟨p,v,g,e⟩
  obtain ⟨i,y⟩ := appears s.frequent
  have k := (v.dvd_iff_one_le_factorization (show a ≠ 0 from
    (show 0 < a by rw [←y];exact t.path.pos i).ne')).mp e
  have f : 0 < fee p a := by
    unfold fee
    rw [Nat.factorization_eq_zero_of_not_dvd l]
    omega
  have m (j) : c j ∈ ({a,b,w} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    exact s.cover j
  obtain ⟨z,u,r,g⟩ := supplier t m s.frequent v f
  simp only [mem_insert,mem_singleton] at u
  have z' : z=b := by
    rcases u with j|j|j
    · rw [j] at g
      omega
    · exact j
    exact (r (j.symm ▸ s.sparse)).elim
  rw [z'] at g
  have q : p ∣ σ 1 b := by
    by_contra u
    unfold fee at g
    rw [Nat.factorization_eq_zero_of_not_dvd u] at g
    omega
  exact ⟨q,fun z => s.symm.no_self t d h ⟨p,v,q,z⟩⟩

#print axioms Shape.no_self
#print axioms Shape.support
end
end SigmaAlphabetCosts
