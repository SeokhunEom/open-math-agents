import SigmaDunlinAll

/-! Mixed prime orders for square parts, and a test for frequent sixth powers or pairs of fourth powers. -/

/- A completely multiplicative weight adapted to the two allowed orders. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaDunlin (Allowed expansion ceiling gives)

private lemma takeLeft {P : Prop} [Decidable P] (h : P) {a b : ℕ} :
    (if P then a else b)=a := by simp [h]

private lemma takeRight {P : Prop} [Decidable P] (h : ¬P) {a b : ℕ} :
    (if P then a else b)=b := by simp [h]

def tag (ℓ p : ℕ) : ℕ :=
  if Allowed 3 p then 1 else if p=ℓ then p-1 else if ℓ∣p-1 then p else p^2

def weight (ℓ : ℕ) : ℕ →*₀ ℕ where
  toFun n := if n=0 then 0 else (n.primeFactorsList.map (tag ℓ)).prod
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    by_cases a : m=0
    · simp [a]
    by_cases b : n=0
    · simp [b]
    simp only [mul_ne_zero a b,a,b,↓reduceIte]
    simpa using ((Nat.perm_primeFactorsList_mul a b).map (tag ℓ)).prod_eq

lemma prime (p₀ : p.Prime) : weight ℓ p=tag ℓ p := by
  simp [weight,p₀.ne_zero,Nat.primeFactorsList_prime p₀]

lemma decompose (t : n≠0) :
    weight ℓ n=∏ p ∈ n.primeFactors,(tag ℓ p)^n.factorization p := by
  have e := congrArg (weight ℓ) (show (∏ p ∈ n.primeFactors,p^n.factorization p)=n from
    Nat.prod_factorization_pow_eq_self t)
  rw [map_prod] at e
  rw [←e]
  exact prod_congr rfl fun p i => by
    rw [map_pow,prime (Nat.prime_of_mem_primeFactors i)]

lemma tag_range (ℓ : ℕ) (p₀ : p.Prime) : 0< tag ℓ p ∧ tag ℓ p≤ p^2 := by
  have a := p₀.two_le
  have b : p≤ p^2 := by nlinarith
  unfold tag
  split_ifs <;> omega

lemma positive (ℓ : ℕ) (t : 0< n) : 0< weight ℓ n := by
  rw [decompose t.ne']
  apply prod_pos
  exact fun p i => pow_pos (tag_range ℓ (Nat.prime_of_mem_primeFactors i)).1 _

lemma upper (ℓ n : ℕ) : weight ℓ n≤ n^2 := by
  by_cases t : n=0
  · simp [t]
  rw [decompose t]
  have a := SigmaDunlin.monoProd (s:=n.primeFactors)
    (fun p i => Nat.pow_le_pow_left (tag_range ℓ (Nat.prime_of_mem_primeFactors i)).2
      (n.factorization p))
  exact a.trans (by
    simp_rw [←pow_mul,mul_comm 2,pow_mul]
    rw [prod_pow,show (∏ p ∈ n.primeFactors,p^n.factorization p)=n from
      Nat.prod_factorization_pow_eq_self t])

lemma of_dvd (ℓ : ℕ) (u : n∣m) (v : 0< m) : weight ℓ n ≤ weight ℓ m :=
  Nat.le_of_dvd (positive ℓ v) (map_dvd (weight ℓ) u)

#print axioms tag
#print axioms weight
#print axioms prime
#print axioms decompose
#print axioms tag_range
#print axioms positive
#print axioms upper
#print axioms of_dvd
end
end SigmaCurlew

/- Prime divisors of a divisor sum reflect the prime divisors of the augmented exponent. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaDunlin (Allowed expansion ceiling gives)

def orders (ℓ a : ℕ) :=
  ∀ q : ℕ,q.Prime → q∣a+1 → q=3 ∨ q=ℓ

def covered (ℓ n : ℕ) :=
  ∀ q : ℕ,q.Prime → q∣n → Allowed 3 q ∨ Allowed ℓ q

lemma orders.three (z : orders ℓ a) (h : ¬ℓ∣a+1) : orders 3 a := by
  intro q r v
  exact Or.inl ((z q r v).resolve_right fun e => h (e ▸ v))

lemma support (z : orders ℓ a) (pr : p.Prime) : covered ℓ (σ 1 (p^a)) := by
  intro q t f
  let _ : Fact q.Prime := ⟨t⟩
  rw [sigma_one_apply_prime_pow pr] at f
  have u := (ZMod.natCast_eq_zero_iff _ _).mpr f
  push_cast at u
  have g : (p:ZMod q)^(a+1)=1 := by
    apply sub_eq_zero.mp
    rw [←geom_sum_mul,u,zero_mul]
  have y : (p:ZMod q)≠0 := by
    intro b
    rw [b,zero_pow (by omega)] at g
    exact zero_ne_one g
  have o := orderOf_dvd_of_pow_eq_one g
  have m := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one y)
  by_cases s : orderOf (p:ZMod q)=1
  · have i := pow_orderOf_eq_one (p:ZMod q)
    rw [s,pow_one] at i
    rw [i] at u
    have b := (ZMod.natCast_eq_zero_iff (a+1) q).mp (by simpa using u)
    exact (z _ t b).imp Or.inl Or.inl
  obtain ⟨r,l,k⟩ := Nat.exists_prime_and_dvd s
  have i := k.trans m
  rcases z r l (k.trans o) with d|d
  · exact Or.inl (Or.inr (d ▸ i))
  exact Or.inr (Or.inr (d ▸ i))

lemma covered.down (y : covered ℓ n) (d : m∣n) : covered ℓ m :=
  fun q t f => y q t (f.trans d)

lemma small (y : covered ℓ n) : weight ℓ n≤ n := by
  by_cases h : n=0
  · simp [h]
  rw [decompose h]
  have v : ∏ p ∈ n.primeFactors,p^n.factorization p=n :=
    Nat.prod_factorization_pow_eq_self h
  apply le_trans _ v.le
  apply SigmaDunlin.monoProd
  intro p i
  apply Nat.pow_le_pow_left
  obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp i
  have := a.two_le
  have t := y p a b
  unfold tag
  rcases t with j|j
  · rw [takeLeft j];omega
  unfold Allowed at j
  split_ifs <;> omega

lemma lost (y : covered 3 n) (h : 0< n) : weight ℓ n=1 := by
  rw [decompose h.ne']
  apply prod_eq_one
  intro p i
  obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp i
  have t := (y p a b).elim id id
  rw [tag,takeLeft t,one_pow]

#print axioms orders
#print axioms covered
#print axioms orders.three
#print axioms support
#print axioms covered.down
#print axioms small
#print axioms lost
end
end SigmaCurlew

/- Discount a forced prime in the numerator without losing the gain from the small divisor sum. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaDunlin (Allowed expansion ceiling gives)

lemma large (l : ℓ.Prime) (b : 5≤ℓ) (pr : p.Prime) (j : ℓ∣p-1) :
    2*ℓ ≤ p-1 := by
  obtain ⟨k,r⟩ := j
  have t := l.eq_two_or_odd
  have w := pr.eq_two_or_odd
  have u := pr.two_le
  have i : 2≤ k := by
    by_contra! q
    interval_cases k <;> simp at r <;> omega
  exact r.symm ▸ (by rw [mul_comm];exact Nat.mul_le_mul_left ℓ i : 2*ℓ≤ℓ*k)

lemma strip (l : ℓ.Prime) (b : 5≤ℓ) (h : covered ℓ n) (d : ℓ∣n) :
    ℓ*weight ℓ n ≤ (ℓ-1)*n := by
  obtain ⟨k,rfl⟩ := d
  have e := small (h.down (dvd_mul_left k ℓ))
  have v : tag ℓ ℓ ≤ ℓ-1 := by
    unfold tag
    split_ifs <;> omega
  rw [map_mul,prime l,←mul_assoc,mul_comm ℓ]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ v) e).trans (by rw [mul_assoc])

lemma near (pr : p.Prime) (u : 2*ℓ≤ p-1) (b : 5≤ℓ) (a : ℕ) :
    2*(ℓ-1)*σ 1 (p^a) ≤ (2*ℓ-1)*p^a := by
  have e : 2*(ℓ-1)*p ≤ (2*ℓ-1)*(p-1) := by
    have h := pr.two_le
    have t : 2*(ℓ-1)+1=2*ℓ-1 := by omega
    rw [←t,add_mul,one_mul]
    conv_lhs => rw [←Nat.sub_add_cancel (by omega : 1≤p),mul_add,mul_one]
    exact Nat.add_le_add_left (by omega) _
  have r : σ 1 (p^a)*(p-1) ≤ p*p^a := by
    rw [sigma_one_apply_prime_pow pr,geom_sum_mul_of_one_le pr.one_lt.le,pow_succ',Nat.sub_le_iff_le_add]
    omega
  apply le_of_mul_le_mul_right _ (by omega : 0< p-1)
  calc
    _ = 2*(ℓ-1)*(σ 1 (p^a)*(p-1)) := mul_assoc ..
    _ ≤ 2*(ℓ-1)*(p*p^a) := Nat.mul_le_mul_left _ r
    _ = 2*(ℓ-1)*p*p^a := (mul_assoc ..).symm
    _ ≤ (2*ℓ-1)*(p-1)*p^a := Nat.mul_le_mul_right _ e
    _ = _ := by ring

lemma receive (l : ℓ.Prime) (b : 5≤ℓ) (pr : p.Prime)
    (z : orders ℓ a) (j : ℓ∣p-1) (s : ℓ∣a+1) :
    2*ℓ*weight ℓ (σ 1 (p^a)) ≤ (2*ℓ-1)*p^a := by
  have w := strip l b (support z pr) (gives pr j s)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 2 w).trans (by rw [←mul_assoc];exact near pr (large l b pr j) b _)

#print axioms large
#print axioms strip
#print axioms near
#print axioms receive
end
end SigmaCurlew

/- The only factor with a price above one is the prime defining the second order. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaDunlin (Allowed expansion ceiling gives)

lemma ratio (w : 0< n) (u : a≤ n) : (n+1)^a ≤ 3*n^a := by
  have p : (0:ℝ)< n := by exact_mod_cast w
  have z : (((n:ℝ)+1)/n)^a ≤ 3 := by
    rw [add_div,div_self p.ne',one_div]
    apply (pow_le_pow_right₀ (by simp [inv_nonneg.mpr p.le]) u).trans
    exact Real.one_add_inv_pow_le_exp.trans Real.exp_one_lt_three.le
  rw [div_pow,div_le_iff₀ (pow_pos p _)] at z
  exact_mod_cast z

lemma special (l : ℓ.Prime) (b : 5≤ℓ) (h : a+1≤ℓ) (z : orders ℓ a) :
    weight ℓ (σ 1 (ℓ^a)) ≤ 6*(ℓ-1)^a := by
  have w : ℓ^a ≤ 3*(ℓ-1)^a := by
    simpa only [Nat.sub_add_cancel (by omega : 1≤ℓ)] using
      ratio (by omega : 0<ℓ-1) (by omega : a≤ℓ-1)
  exact (small (support z l)).trans ((ceiling l _).trans
    ((Nat.mul_le_mul_left 2 w).trans (by rw [←mul_assoc];norm_num)))

lemma lower (b : 5≤ℓ) (pr : p.Prime) (v : ¬Allowed 3 p) :
    4≤ tag ℓ p := by
  have w := pr.two_le
  unfold tag
  rw [takeRight v]
  split_ifs with s t
  · omega
  · have := Nat.le_of_dvd (by omega : 0< p-1) t
    omega
  nlinarith

def paid (ℓ p a : ℕ) := Allowed ℓ p ∧ ℓ∣a+1

lemma cheap (b : 5≤ℓ) (pr : p.Prime) (t : 2≤ a)
    (z : orders ℓ a) (r : ¬Allowed 3 p) (h : ¬paid ℓ p a) :
    8*weight ℓ (σ 1 (p^a)) ≤ (tag ℓ p)^a := by
  by_cases e : ℓ∣a+1
  · have u : ¬Allowed ℓ p := fun v => h ⟨v,e⟩
    have k := Nat.le_of_dvd (by omega : 0< a+1) e
    have v : 16 ≤ p^a := by
      exact (Nat.pow_le_pow_left pr.two_le 4).trans (Nat.pow_le_pow_right pr.pos (by omega))
    have f : tag ℓ p=p^2 := by
      rw [tag,takeRight r,takeRight (fun j => u (Or.inl j)),takeRight (fun j => u (Or.inr j))]
    rw [f,←pow_mul,mul_comm 2,pow_mul,sq]
    apply (Nat.mul_le_mul_left 8 ((small (support z pr)).trans (ceiling pr _))).trans
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ v
  rw [lost (support (z.three e) pr) (sigma_pos _ _ (pow_ne_zero _ pr.ne_zero))]
  exact (show 8*1≤4^2 by decide).trans ((Nat.pow_le_pow_left (lower b pr r) 2).trans
    (Nat.pow_le_pow_right (tag_range ℓ pr).1 t))

#print axioms ratio
#print axioms special
#print axioms lower
#print axioms paid
#print axioms cheap
end
end SigmaCurlew

/- A sevenfold allowance travels with the prime equal to the second order. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaDunlin (Allowed expansion ceiling gives)

def fee (ℓ p : ℕ) := if p=ℓ then 7 else 1
def credit (ℓ p a : ℕ) := if paid ℓ p a then 1 else 7

structure Part (ℓ p a : ℕ) : Prop where
  lo : 2≤ a
  ord : orders ℓ a
  avoid : ¬Allowed 3 p
  cap : p=ℓ → ℓ∣a+1 → a+1≤ℓ

lemma local_bound (l : ℓ.Prime) (b : 5≤ℓ) (pr : p.Prime) (u : Part ℓ p a) :
    2*ℓ*(weight ℓ (σ 1 (p^a))*credit ℓ p a) ≤ (2*ℓ-1)*(tag ℓ p^a*fee ℓ p) := by
  have r := u.avoid
  unfold credit fee
  by_cases v : paid ℓ p a
  · rw [takeLeft v,mul_one]
    by_cases s : p=ℓ
    · subst p
      rw [takeLeft rfl,tag,takeRight r,takeLeft rfl]
      have j : 2*ℓ*6 ≤ (2*ℓ-1)*7 := by omega
      apply (Nat.mul_le_mul_left _ (special l b (u.cap rfl v.2) u.ord)).trans
      rw [←mul_assoc,mul_comm ((ℓ-1)^a),←mul_assoc]
      exact Nat.mul_le_mul_right _ j
    have w := v.1.resolve_left s
    rw [takeRight s,mul_one,tag,takeRight r,takeRight s,takeLeft w]
    exact receive l b pr u.ord w v.2
  rw [takeRight v]
  have j := cheap b pr u.lo u.ord r v
  have t := Nat.mul_le_mul_right (weight ℓ (σ 1 (p^a)))
    (show 2*ℓ*7 ≤ (2*ℓ-1)*8 by omega)
  rw [mul_comm _ 7,←mul_assoc]
  apply t.trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (j.trans (Nat.le_mul_of_pos_right _ (by split <;> decide)))

def charge (ℓ n : ℕ) := if ℓ∣n then 7 else 1

lemma fees (l : ℓ.Prime) (h : 0< n) :
    ∏ p ∈ n.primeFactors,fee ℓ p = charge ℓ n := by
  by_cases v : ℓ∣n
  · rw [prod_eq_single_of_mem ℓ (Nat.mem_primeFactors.mpr ⟨l,v,h.ne'⟩),fee,
      takeLeft rfl,charge,takeLeft v]
    intro p _ r
    rw [fee,takeRight r]
  rw [charge,takeRight v]
  apply prod_eq_one
  intro p i
  rw [fee,takeRight (fun e : p=ℓ => v (e ▸ Nat.dvd_of_mem_primeFactors i))]

#print axioms fee
#print axioms credit
#print axioms Part.lo
#print axioms local_bound
#print axioms charge
#print axioms fees
end
end SigmaCurlew

/- When the next cofactor contains the distinguished prime, some current factor pays the allowance. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaDunlin (Allowed expansion ceiling gives)

def Link (n m : ℕ) := ∃ a b : ℕ,n.Coprime a ∧ σ 1 n*(a+1)=m*b+1
def Mixed (ℓ n : ℕ) := ∀ p ∈ n.primeFactors,Part ℓ p (n.factorization p)

lemma discharge (l : ℓ.Prime) (h : ∀ p ∈ n.primeFactors,paid ℓ p (n.factorization p))
    (g : 1< n) (s : Link n m) : ¬ℓ∣m := by
  obtain ⟨a,b,w,s⟩ := s
  intro f
  have t := dvd_mul_of_dvd_left f b
  by_cases e : ∃ p ∈ n.primeFactors,ℓ∣p-1
  · obtain ⟨p,i,r⟩ := e
    have j := (gives (Nat.prime_of_mem_primeFactors i) r (h p i).2).trans
      (dvd_prod_of_mem (fun q => σ 1 (q^n.factorization q)) i)
    rw [←expansion (by omega : n≠0)] at j
    have v := dvd_mul_of_dvd_left j (a+1)
    rw [s] at v
    exact l.not_dvd_one ((Nat.dvd_add_right t).mp v)
  push Not at e
  have z : ∀ p ∈ n.primeFactors,p=ℓ := fun p i => (h p i).1.resolve_right (e p i)
  obtain ⟨p,i⟩ := Nat.nonempty_primeFactors.mpr g
  have d := Nat.dvd_of_mem_primeFactors i
  rw [z p i] at d
  exact SigmaDunlin.pure l d s (l.coprime_iff_not_dvd.mp (w.of_dvd_left d)) z g t

lemma transfer (l : ℓ.Prime) (g : 1< n) (s : Link n m) :
    charge ℓ m ≤ ∏ p ∈ n.primeFactors,credit ℓ p (n.factorization p) := by
  have v : 0<∏ p ∈ n.primeFactors,credit ℓ p (n.factorization p) := by
    apply prod_pos
    intro p _
    unfold credit
    split <;> decide
  unfold charge
  split
  next t =>
    have q : ¬∀ p ∈ n.primeFactors,paid ℓ p (n.factorization p) :=
      fun h => discharge l h g s t
    push Not at q
    obtain ⟨p,i,r⟩ := q
    have w := dvd_prod_of_mem (fun p => credit ℓ p (n.factorization p)) i
    rw [show credit ℓ p (n.factorization p)=7 from takeRight r] at w
    exact Nat.le_of_dvd v w
  exact v

lemma weaken (b : 5≤ℓ) (k₀ : 0< k) (w : (2*ℓ)^k*u≤(2*ℓ-1)^k*v) :
    2*ℓ*u ≤ (2*ℓ-1)*v := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero k₀.ne'
  have j := Nat.pow_le_pow_left (Nat.sub_le (2*ℓ) 1) r
  apply le_of_mul_le_mul_left _ (show 0<(2*ℓ-1)^r from pow_pos (by omega) _)
  rw [pow_succ,pow_succ,mul_assoc _ _ u,mul_assoc _ _ v] at w
  exact (Nat.mul_le_mul_right _ j).trans w

#print axioms Link
#print axioms Mixed
#print axioms discharge
#print axioms transfer
#print axioms weaken
end
end SigmaCurlew

/- The charge at the right endpoint is offset by discounts from prime factors at the left. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaDunlin (Allowed expansion ceiling gives)

lemma balance (l : ℓ.Prime) (b : 5≤ℓ) (g : 1< n) (s : Link n m) (h : Mixed ℓ n) :
    2*ℓ*(weight ℓ (σ 1 n)*charge ℓ m) ≤ (2*ℓ-1)*(weight ℓ n*charge ℓ n) := by
  have w := SigmaDunlin.monoProd (s:=n.primeFactors)
    (fun p i => local_bound l b (Nat.prime_of_mem_primeFactors i) (h p i))
  have u := Nat.zero_lt_of_lt g
  simp only [prod_mul_distrib,prod_const] at w
  rw [←mul_pow,fees l u,←decompose u.ne',←map_prod,←expansion u.ne'] at w
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (transfer l g s))).trans
    (weaken b (card_pos.mpr (Nat.nonempty_primeFactors.mpr g)) w)

lemma charge_bounds (ℓ n : ℕ) : 1≤ charge ℓ n ∧ charge ℓ n≤7 := by
  unfold charge
  split <;> decide

def bill (ℓ n : ℕ) := if Mixed ℓ n then 1 else 16*n^4

lemma step (l : ℓ.Prime) (b : 5≤ℓ) (g : 1< n) (s : Link n m) :
    2*ℓ*(weight ℓ (σ 1 n)*charge ℓ m) ≤
      (2*ℓ-1)*(weight ℓ n*charge ℓ n)*bill ℓ n := by
  unfold bill
  split
  next h => rw [mul_one];exact balance l b g s h
  have r : weight ℓ (σ 1 n) ≤ n^4 :=
    (upper ℓ _).trans ((Nat.pow_le_pow_left (sigma_le_pow_succ 1 n) 2).trans
      (by rw [←pow_mul]))
  have j := Nat.mul_pos (positive ℓ (Nat.zero_lt_of_lt g)) (charge_bounds ℓ n).1
  calc
    _ ≤ 2*ℓ*(n^4*7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul r (charge_bounds ℓ m).2)
    _ = 2*ℓ*7*n^4 := by ring
    _ ≤ (2*ℓ-1)*16*n^4 := Nat.mul_le_mul_right _ (by omega)
    _ = (2*ℓ-1)*(16*n^4) := mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ j)

#print axioms balance
#print axioms charge_bounds
#print axioms bill
#print axioms step
end
end SigmaCurlew

/- Telescope the endpoint charges and cancel the positive weight of the product of numerators. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaDunlin (Allowed expansion ceiling gives)

lemma telescope (ℓ n : ℕ) (c : ℕ → ℕ) :
    ∏ i ∈ range n,charge ℓ (c i) ≤ (∏ i ∈ range n,charge ℓ (c (i+1)))*7 := by
  let f := fun i => charge ℓ (c i)
  calc
    _ ≤ (∏ i ∈ range n,f i)*f n := Nat.le_mul_of_pos_right _ (charge_bounds ℓ (c n)).1
    _ = (∏ i ∈ range n,f (i+1))*f 0 := (prod_range_succ f n).symm.trans (prod_range_succ' f n)
    _ ≤ _ := Nat.mul_le_mul_left _ (charge_bounds ℓ _).2

theorem product (l : ℓ.Prime) (b : 5≤ℓ)
    (g : ∀ i< n,1< c i) (s : ∀ i< n,Link (c i) (c (i+1)))
    (j : (∏ i ∈ range n,c i)∣d*SigmaDunlin.total c (range n)) (u : 0< d) :
    (2*ℓ)^n ≤ (2*ℓ-1)^n*(7*d^2)*(∏ i ∈ range n,bill ℓ (c i)) := by
  let N := SigmaDunlin.total c (range n)
  let Q := ∏ i ∈ range n,charge ℓ (c (i+1))
  let R := ∏ i ∈ range n,bill ℓ (c i)
  have v : 0< N := by
    apply prod_pos
    intro i t
    exact sigma_pos _ _ (Nat.zero_lt_of_lt (g i (mem_range.mp t))).ne'
  have w : 0< Q := prod_pos fun _ _ => (charge_bounds _ _).1
  have e := of_dvd ℓ j (Nat.mul_pos u v)
  rw [map_mul] at e
  have t := e.trans (Nat.mul_le_mul_right _ (upper ℓ d))
  have r := SigmaDunlin.monoProd (s:=range n)
    (fun i a => step l b (g i (mem_range.mp a)) (s i (mem_range.mp a)))
  simp only [prod_mul_distrib,prod_const,card_range] at r
  rw [←mul_pow,←map_prod (weight ℓ),←map_prod (weight ℓ)] at r
  apply le_of_mul_le_mul_right _ (Nat.mul_pos (positive ℓ v) w)
  apply r.trans
  calc
    _ ≤ (2*ℓ-1)^n*((d^2*weight ℓ N)*(Q*7))*R :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul t (telescope ℓ n c)))
    _ = _ := by unfold R;ring

#print axioms telescope
#print axioms product
end
end SigmaCurlew

/- An integral estimate for the length using the binary size of the allowed loss. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaDunlin (Allowed expansion ceiling gives)

lemma progression (t k : ℕ) : (t+k)*t^k ≤ t*(t+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    calc
      _ = ((t+k+1)*t)*t^k := by ring
      _ ≤ ((t+k)*(t+1))*t^k := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (t+k)*t^k*(t+1) := by ring
      _ ≤ t*(t+1)^k*(t+1) := Nat.mul_le_mul_right _ ih
      _ = _ := mul_assoc ..

lemma twice (v : 0< t) : 2*t^t ≤ (t+1)^t := by
  apply le_of_mul_le_mul_left _ v
  rw [←mul_assoc,mul_two]
  exact progression t t

lemma cutoff (v : 0< t) (h : (t+1)^n≤ t^n*2^m) : n ≤ t*m := by
  by_contra! e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e.le
  have j : 0< k := by omega
  rw [pow_add,pow_add,mul_right_comm (t^(t*m))] at h
  have b := Nat.pow_le_pow_left (twice v) m
  rw [mul_pow,mul_comm,←pow_mul,←pow_mul] at b
  have a := h.trans (Nat.mul_le_mul_right (t^k) b)
  exact (Nat.pow_lt_pow_left (Nat.lt_succ_self t) j.ne').not_ge
    (le_of_mul_le_mul_left a (by positivity))

def exceptions (ℓ : ℕ) (c : ℕ → ℕ) (n : ℕ) :=
  (range n).filter fun i => ¬Mixed ℓ (c i)

lemma bills (ℓ : ℕ) (g : ∀ i< n,c i≤2^B) :
    ∏ i ∈ range n,bill ℓ (c i) ≤ 2^((4*B+4)*(exceptions ℓ c n).card) := by
  let S := exceptions ℓ c n
  have r : S⊆range n := filter_subset _ _
  rw [←prod_subset r (f:=fun i => bill ℓ (c i)),pow_mul,←prod_const]
  · apply SigmaDunlin.monoProd
    intro i e
    obtain ⟨t,h⟩ := mem_filter.mp e
    rw [bill,takeRight h,pow_add,mul_comm 4,pow_mul,mul_comm 16]
    exact Nat.mul_le_mul_right (2^4) (Nat.pow_le_pow_left (g i (mem_range.mp t)) _)
  intro i v e
  have w : Mixed ℓ (c i) := of_not_not fun h => e (mem_filter.mpr ⟨v,h⟩)
  rw [bill,takeLeft w]

#print axioms progression
#print axioms twice
#print axioms cutoff
#print axioms exceptions
#print axioms bills
end
end SigmaCurlew

/- A finite length bound for the mixed exponents, with no restriction on the exceptional positions. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaDunlin (Allowed expansion ceiling gives)

lemma truncate (s : SigmaDunlin.Chain c B (n+1)) : SigmaDunlin.Chain c B n :=
  ⟨fun i r => s.lo i (by omega),fun i r => s.hi i (by omega),
    fun i r => s.step i (by omega)⟩

theorem length (l : ℓ.Prime) (b : 5≤ℓ) (s : SigmaDunlin.Chain c B (n+1))
    (h : SigmaDunlin.den c n ≤ 2^m) :
    n ≤ (2*ℓ-1)*(3+2*m+(4*B+4)*(exceptions ℓ c n).card) := by
  have g := (truncate s).window
  have y := product l b g.lo (fun i r => s.step i (by omega)) g.covers g.pos
  have t : 7*(SigmaDunlin.den c n)^2≤2^(3+2*m) := by
    rw [pow_add,mul_comm 2,pow_mul]
    exact Nat.mul_le_mul (by decide : 7≤(2:ℕ)^3) (Nat.pow_le_pow_left h _)
  apply cutoff (by omega : 0<2*ℓ-1)
  rw [Nat.sub_add_cancel (by omega : 1≤2*ℓ),pow_add,←mul_assoc]
  exact y.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ t) (bills ℓ g.hi))

def span (ℓ B : ℕ) := (2*ℓ-1)*(4*B+9)+1

lemma budget (w : ℓ≤ K) (v : 0< m) (t : j≤ m) :
    (2*ℓ-1)*(3+2*m+(4*B+4)*j) < span K B*m := by
  have a : 3+2*m+(4*B+4)*j≤(4*B+9)*m := by
    have u := Nat.mul_le_mul_left (4*B+4) t
    simp only [add_mul] at u ⊢
    omega
  unfold span
  conv_rhs => rw [add_mul,one_mul,mul_assoc (2*K-1)]
  exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : 2*ℓ-1≤2*K-1) a)
    (Nat.lt_add_of_pos_right v)

theorem frequency (l : ℓ.Prime) (b : 5≤ℓ) (w : ℓ≤ K) (v : 0< m)
    (s : SigmaDunlin.Chain c B (span K B*m+1))
    (h : SigmaDunlin.den c (span K B*m) ≤ 2^m) :
    m < (exceptions ℓ c (span K B*m)).card := by
  by_contra! r
  exact (budget w v r).not_ge (length l b s h)

#print axioms truncate
#print axioms length
#print axioms span
#print axioms budget
#print axioms frequency
end
end SigmaCurlew

/- A single prime in the residue class one changes the divisor sum modulo three. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaDunlin (Allowed expansion ceiling gives)

lemma sum_two (e : Even a) (r : p%3=2) :
    (∑ i ∈ range (a+1),p^i) ≡ 1 [MOD 3] := by
  obtain ⟨k,rfl⟩ := e
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [show k.succ+k.succ+1=k+k+1+1+1 by omega,sum_range_succ,sum_range_succ,
      pow_succ p (k+k+1),add_assoc]
    have z : 3∣p^(k+k+1)+p^(k+k+1)*p := by
      simpa [mul_add] using (dvd_mul_of_dvd_right (show 3∣1+p by omega) (p^(k+k+1)))
    simpa using ih.add (Nat.modEq_zero_iff_dvd.mpr z)

lemma sum_one (pr : p.Prime) (r : 3∣p-1) (a : ℕ) :
    σ 1 (p^a) ≡ a+1 [MOD 3] := by
  have h : p ≡ 1 [MOD 3] :=
    ((Nat.modEq_iff_dvd' pr.one_lt.le).mpr r).symm
  rw [sigma_one_apply_prime_pow pr]
  have g : (∑ k ∈ range (a+1),p^k) ≡ (∑ _ ∈ range (a+1),(1:ℕ)) [MOD 3] :=
    Nat.ModEq.sum fun k _ => by simpa using h.pow k
  simpa using g

lemma exceptional (u : 0< n) (r : ¬3∣n) (i : p∈n.primeFactors)
    (v : 3∣p-1) (z : n.factorization p+1 ≡ 2 [MOD 3])
    (e : ∀ q ∈ n.primeFactors,Even (n.factorization q))
    (s : ∀ q ∈ n.primeFactors,3∣q-1 → q=p) :
    σ 1 n ≡ 2 [MOD 3] := by
  have t (q : ℕ) (j : q∈n.primeFactors) :
      σ 1 (q^n.factorization q) ≡ (if q=p then 2 else 1) [MOD 3] := by
    have l := Nat.prime_of_mem_primeFactors j
    split
    next y => subst q;exact (sum_one l v _).trans z
    next y =>
      have g : ¬3∣q-1 := fun f => y (s q j f)
      have h : ¬3∣q := fun f => r (f.trans (Nat.dvd_of_mem_primeFactors j))
      rw [sigma_one_apply_prime_pow l]
      exact sum_two (e q j) (by omega)
  rw [expansion u.ne']
  have w := Nat.ModEq.prod t
  rw [prod_eq_single_of_mem p i (f:=fun q => if q=p then (2:ℕ) else 1)
    (fun q _ j => takeRight j),takeLeft rfl] at w
  exact w

#print axioms sum_two
#print axioms sum_one
#print axioms exceptional
end
end SigmaCurlew

/- If only one factor can change the residue then the next cofactor is divisible by three. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaDunlin (Allowed expansion ceiling gives)

def specialAt (n p : ℕ) :=
  p∈n.primeFactors ∧ 3∣p-1 ∧ ¬3∣n.factorization p+1

structure Thin (ℓ n : ℕ) : Prop where
  lo : ∀ p ∈ n.primeFactors,2≤ n.factorization p
  even : ∀ p ∈ n.primeFactors,Even (n.factorization p)
  ord : ∀ p ∈ n.primeFactors,orders ℓ (n.factorization p)
  cap : ℓ∈n.primeFactors → ℓ∣n.factorization ℓ+1 → n.factorization ℓ+1≤ℓ
  flip : ∀ p,specialAt n p → n.factorization p+1 ≡ 2 [MOD 3]
  unique : ∀ p q,specialAt n p → specialAt n q → p=q

lemma thin (e : Thin ℓ n) (u : 0< n) (w : ¬3∣σ 1 n) (f : ¬σ 1 n ≡ 2 [MOD 3])
    (r : ¬3∣n) : Mixed ℓ n := by
  have h (p) (i : p∈n.primeFactors) (v : 3∣p-1) : specialAt n p := by
    refine ⟨i,v,fun t => w ?_⟩
    rw [expansion u.ne']
    exact (gives (Nat.prime_of_mem_primeFactors i) v t).trans
      (dvd_prod_of_mem (fun q => σ 1 (q^n.factorization q)) i)
  intro p i
  refine ⟨e.lo p i,e.ord p i,?_,fun z => ?_⟩
  · rintro (j|j)
    · exact r (j ▸ Nat.dvd_of_mem_primeFactors i)
    have t := h p i j
    exact f (exceptional u r i j (e.flip p t) e.even
      (fun q k v => e.unique q p (h q k v) t))
  · subst p;exact e.cap i

structure Test (c : ℕ → ℕ) (n : ℕ) : Prop where
  clean : ∀ i< n,¬3∣σ 1 (c i)
  force : ∀ i< n,σ 1 (c i) ≡ 2 [MOD 3] → 3∣c (i+1)

def threes (c : ℕ → ℕ) (n : ℕ) := (range n).filter fun i => 3∣c i
def outliers (ℓ : ℕ) (c : ℕ → ℕ) (n : ℕ) := (range n).filter fun i => ¬Thin ℓ (c i)

lemma count_three (g : SigmaDunlin.Window c B n d) (t : Test c n) (v : d≤2^m) :
    (threes c n).card≤ m := by
  let S := threes c n
  have a : S⊆range n := filter_subset _ _
  have r := (prod_dvd_prod_of_dvd (fun _ => 3) c (s:=S) (fun i j => (mem_filter.mp j).2)).trans
    ((prod_dvd_prod_of_subset _ _ c a).trans g.covers)
  rw [prod_const] at r
  have w : Nat.Coprime 3 (SigmaDunlin.total c (range n)) :=
    Nat.Coprime.prod_right fun i j => Nat.prime_three.coprime_iff_not_dvd.mpr
      (t.clean i (mem_range.mp j))
  have j := (Nat.le_of_dvd g.pos ((w.pow_left _).dvd_of_dvd_mul_right r)).trans v
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
    ((Nat.pow_le_pow_left (by decide : 2≤3) _).trans j)

#print axioms specialAt
#print axioms Thin.cap
#print axioms thin
#print axioms Test.force
#print axioms threes
#print axioms outliers
#print axioms count_three
end
end SigmaCurlew

/- The residue test costs at most two occurrences per factor three in the reduced denominator, plus one endpoint. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaDunlin (Allowed expansion ceiling gives)

lemma cover (ℓ : ℕ) (g : SigmaDunlin.Window c B n d) (t : Test c n) (v : d≤2^m) :
    (exceptions ℓ c n).card ≤ (outliers ℓ c n).card+2*m+1 := by
  let S := threes c n
  let U := outliers ℓ c n
  have a : exceptions ℓ c n ⊆ U ∪ S ∪ (insert n S).image Nat.pred := by
    intro i e
    obtain ⟨j,w⟩ := mem_filter.mp e
    have r := mem_range.mp j
    by_cases f : Thin ℓ (c i)
    · by_cases k : 3∣c i
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨j,k⟩))
      have y : σ 1 (c i) ≡ 2 [MOD 3] :=
        of_not_not fun b => w (thin f (Nat.zero_lt_of_lt (g.lo i r)) (t.clean i r) b k)
      apply mem_union_right
      refine mem_image.mpr ⟨i+1,?_,rfl⟩
      rcases (show i+1≤ n from r).eq_or_lt with u|u
      · exact mem_insert.mpr (Or.inl u)
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr u,t.force i r y⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨j,f⟩))
  have e := (card_le_card a).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_image_le.trans (card_insert_le _ _))))
  have z : S.card≤ m := count_three g t v
  change _ ≤ U.card+2*m+1
  omega

def width (K B : ℕ) := span K B*4

theorem lower_count (l : ℓ.Prime) (b : 5≤ℓ) (w : ℓ≤ K) (v : 0< m)
    (s : SigmaDunlin.Chain c B (width K B*m+1)) (t : Test c (width K B*m))
    (h : SigmaDunlin.den c (width K B*m) ≤ 2^m) :
    m < (outliers ℓ c (width K B*m)).card := by
  have e := cover ℓ (truncate s).window t h
  have u : 4*m < (exceptions ℓ c (width K B*m)).card := by
    rw [width,mul_assoc] at s h ⊢
    exact frequency l b w (by omega) s
      (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  omega

#print axioms cover
#print axioms width
#print axioms lower_count
end
end SigmaCurlew

/- A concrete alternative for square cofactors. Two separate fourth powers in the residue class one, or a sixth power. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaDunlin (Allowed expansion ceiling gives)

def Twin (n : ℕ) : Prop :=
  ∃ p ∈ n.primeFactors,∃ q ∈ n.primeFactors,p≠q ∧ 3∣p-1 ∧ 3∣q-1 ∧
    n.factorization p=4 ∧ n.factorization q=4

def Tall (n : ℕ) := ∃ p ∈ n.primeFactors,6≤ n.factorization p

lemma thin_of_square (h : IsSquare n) (v : ¬Tall n) (z : ¬Twin n) : Thin 5 n := by
  have w (p : ℕ) (i : p∈n.primeFactors) : n.factorization p=2 ∨ n.factorization p=4 := by
    obtain ⟨q,r⟩ := h
    obtain ⟨a,b,g⟩ := Nat.mem_primeFactors.mp i
    have t := (a.dvd_iff_one_le_factorization g).mp b
    have d : ¬6≤ n.factorization p := fun j => v ⟨p,i,j⟩
    have k : q≠0 := by intro u;simp [u] at r;contradiction
    have e : n.factorization p=q.factorization p+q.factorization p := by
      rw [r,Nat.factorization_mul k k,Finsupp.add_apply]
    omega
  have j (p) (a : specialAt n p) : n.factorization p=4 := by
    have := a.2.2
    rcases w p a.1 with i|i <;> omega
  refine ⟨fun p i => by have := w p i;omega,?_,?_,?_,?_,?_⟩
  · intro p i
    rcases w p i with r|r <;> rw [r] <;> decide
  · intro p i q t d
    rcases w p i with r|r
    · left
      rw [r] at d
      exact (Nat.prime_dvd_prime_iff_eq t Nat.prime_three).mp d
    · right
      rw [r] at d
      exact (Nat.prime_dvd_prime_iff_eq t (by decide : Nat.Prime 5)).mp d
  · intro i _
    have := w 5 i
    omega
  · intro p a
    rw [j p a]
    decide
  · intro p q a b
    by_contra t
    exact z ⟨p,a.1,q,b.1,t,a.2.1,b.2.1,j p a,j q b⟩

def high (c : ℕ → ℕ) (n : ℕ) :=
  (range n).filter fun i => Tall (c i) ∨ Twin (c i)

lemma quartic (q : ∀ i< n, IsSquare (c i)) : outliers 5 c n ⊆ high c n := by
  intro i j
  obtain ⟨t,e⟩ := mem_filter.mp j
  exact mem_filter.mpr ⟨t,or_iff_not_imp_left.mpr fun u =>
    of_not_not fun v => e (thin_of_square (q i (mem_range.mp t)) u v)⟩

#print axioms Twin
#print axioms Tall
#print axioms thin_of_square
#print axioms high
#print axioms quartic
end
end SigmaCurlew

/- Count only large factors away from the primes two and three. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaDunlin (Allowed expansion ceiling gives)

def Hit (n : ℕ) :=
  (∃ p : ℕ,p.Prime ∧ 5≤ p ∧ p^6∣n) ∨
  (∃ p q : ℕ,p.Prime ∧ q.Prime ∧ p≠q ∧ 3∣p-1 ∧ 3∣q-1 ∧ p^4*q^4∣n)

lemma hit (v : Tall n ∨ Twin n) (s : ¬2∣n) (t : ¬3∣n) : Hit n := by
  rcases v with ⟨p,i,a⟩|⟨p,i,q,j,r,d,e,f,g⟩
  · obtain ⟨z,h,k⟩ := Nat.mem_primeFactors.mp i
    have u := z.two_le
    have w := z.eq_two_or_odd
    have b : p≠2 := fun x => s (x ▸ h)
    have c : p≠3 := fun x => t (x ▸ h)
    exact Or.inl ⟨p,z,by omega,(z.pow_dvd_iff_le_factorization k).mpr a⟩
  obtain ⟨z,_,k⟩ := Nat.mem_primeFactors.mp i
  have w := Nat.prime_of_mem_primeFactors j
  have h := ((Nat.coprime_primes z w).mpr r).pow_left 4
  exact Or.inr ⟨p,q,z,w,r,d,e,(h.pow_right 4).mul_dvd_of_dvd_of_dvd
    ((z.pow_dvd_iff_le_factorization k).mpr f.ge)
    ((w.pow_dvd_iff_le_factorization k).mpr g.ge)⟩

lemma Hit.up (v : Hit n) (d : n∣m) : Hit m := by
  rcases v with ⟨p,j,w,u⟩|⟨p,q,j,k,w,r,s,u⟩
  · exact Or.inl ⟨p,j,w,u.trans d⟩
  exact Or.inr ⟨p,q,j,k,w,r,s,u.trans d⟩

def hits (x : ℕ → ℕ) (n : ℕ) := (range n).filter fun i => Hit (x i)

lemma count (s : ∀ i< n, IsSquare (c i)) (u : ∀ i< n,0< i → ¬2∣c i)
    (d : ∀ i< n,c i∣x i) :
    (outliers 5 c n).card ≤ (hits x n).card+(threes c n).card+1 := by
  apply (card_le_card (quartic s)).trans
  have a : high c n ⊆ (hits x n ∪ threes c n) ∪ {0} := by
    intro i r
    obtain ⟨j,t⟩ := mem_filter.mp r
    by_cases e : i=0
    · exact mem_union_right _ (mem_singleton.mpr e)
    by_cases w : 3∣c i
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨j,w⟩))
    have b := mem_range.mp j
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨j,(hit t (u i b (by omega)) w).up (d i b)⟩))
  exact (card_le_card a).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (by rw [card_singleton])))

#print axioms Hit
#print axioms hit
#print axioms Hit.up
#print axioms hits
#print axioms count
end
end SigmaCurlew

/- The binary denominator test for many sixth powers or pairs of fourth powers. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaDunlin (Allowed expansion ceiling gives)

def horizon (B : ℕ) := span 5 B*6

theorem frequent (v : 0< m) (s : SigmaDunlin.Chain c B (horizon B*m+1))
    (t : Test c (horizon B*m)) (q : ∀ i< horizon B*m, IsSquare (c i))
    (u : ∀ i< horizon B*m,0< i → ¬2∣c i) (d : ∀ i< horizon B*m,c i∣x i)
    (h : SigmaDunlin.den c (horizon B*m) ≤ 2^m) :
    m < (hits x (horizon B*m)).card := by
  have e := cover 5 (truncate s).window t h
  have a := count q u d
  have j := count_three (truncate s).window t h
  have r : 6*m < (exceptions 5 c (horizon B*m)).card := by
    rw [horizon,mul_assoc] at s h ⊢
    exact frequency (by decide : Nat.Prime 5) le_rfl le_rfl (by omega) s
      (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  omega

lemma repeated (h : 0< n) (d : p^(a+1)∣n) :
    p^a ∣ n/UniqueFactorizationMonoid.radical n := by
  obtain ⟨k,r⟩ := d
  rw [pow_succ,mul_assoc] at r
  have t : p*k≠0 := by
    intro e
    rw [r,e,mul_zero] at h
    omega
  have v : n∣(p*k)^(a+1) := by
    rw [mul_pow,r,←mul_assoc,←pow_succ]
    exact mul_dvd_mul_left _ (dvd_pow_self k (by omega))
  have w := UniqueFactorizationMonoid.radical_dvd_radical v (pow_ne_zero _ t)
  rw [UniqueFactorizationMonoid.radical_pow _ (by omega : a+1≠0)] at w
  rw [Nat.dvd_div_iff_mul_dvd UniqueFactorizationMonoid.radical_dvd_self,mul_comm _ (p^a)]
  exact (mul_dvd_mul_left _ (w.trans UniqueFactorizationMonoid.radical_dvd_self)).trans
    (dvd_of_eq r.symm)

lemma Hit.size (v : Hit n) (h : 0< n) :
    3125 ≤ n/UniqueFactorizationMonoid.radical n := by
  have y : 0< n/UniqueFactorizationMonoid.radical n :=
    Nat.div_pos (Nat.le_of_dvd h UniqueFactorizationMonoid.radical_dvd_self)
      (Nat.pos_of_dvd_of_pos UniqueFactorizationMonoid.radical_dvd_self h)
  rcases v with ⟨p,_,w,u⟩|⟨p,q,j,k,_,_,_,u⟩
  · exact (Nat.pow_le_pow_left w 5).trans (Nat.le_of_dvd y (repeated (a:=5) h u))
  have m : (p*q)^4∣n := by rw [mul_pow];exact u
  have r : 15 ≤ p*q := by
    have a := j.two_le
    have b := k.two_le
    have f := j.eq_two_or_odd
    have g := k.eq_two_or_odd
    exact (by decide : 15≤5*5).trans (Nat.mul_le_mul (by omega) (by omega))
  exact (by decide : 3125 ≤ 15^3).trans ((Nat.pow_le_pow_left r 3).trans
    (Nat.le_of_dvd y (repeated (a:=3) h m)))

#print axioms horizon
#print axioms frequent
#print axioms repeated
#print axioms Hit.size
end
end SigmaCurlew
