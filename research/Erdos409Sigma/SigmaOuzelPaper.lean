import SigmaPloverPaper

/-! Restrictions on every recurrent suffix of the repeated-factor word in an admissible orbit. -/

/-! A term without a simple prime factor is exactly the product of its repeated prime powers. -/

namespace SigmaOuzel
noncomputable section
open Finset Function SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}

lemma divisor (n : ℕ) : body n ∣ n := Nat.gcd_dvd_left _ _

lemma full (v : 0 < n) (r : n = p*b^2) (d : p ∣ b) : body n=n := by
  have e : n ∣ b^3 := by rw [r,pow_succ' b 2];exact mul_dvd_mul d dvd_rfl
  have a := radical_dvd_radical e (by
    intro z
    have y : b=0 := by simpa using z
    rw [y] at r;norm_num at r;omega)
  rw [radical_pow _ (by decide : 3≠0)] at a
  have q : p*b ∣ rootOf n := by
    rw [rootOf,Nat.dvd_div_iff_mul_dvd (show rad n ∣ n from radical_dvd_self),mul_comm (rad n)]
    exact (mul_dvd_mul_left (p*b) (show rad n ∣ b from a.trans radical_dvd_self)).trans
      (show p*b*b ∣ n by rw [mul_assoc,r,sq])
  have z : n ∣ (p*b)^2 := ⟨p,by rw [r];ring⟩
  exact Nat.dvd_antisymm (divisor _) (Nat.dvd_gcd dvd_rfl (z.trans (pow_dvd_pow_of_dvd q 2)))

lemma part (v : 0 < n) (r : n = p*b^2) (q : p.Prime) (e : body n≠n) :
    n=body n*p ∧ (body n).Coprime p := by
  have g : b^2 ∣ body n :=
    Nat.dvd_gcd (by rw [r];exact Nat.dvd_mul_left ..) (pow_dvd_pow_of_dvd (base r v) _)
  have w : body n ∣ p*b^2 := by rw [←r];exact divisor n
  obtain ⟨z,f⟩ := g
  have l : 0 < b^2 := pos_of_mul_pos_right (r ▸ v : 0 < p*b^2) (Nat.zero_le _)
  rw [f,mul_comm p] at w
  rcases (Nat.dvd_prime q).mp (Nat.dvd_of_mul_dvd_mul_left l w) with h|h
  · have cop : p.Coprime b := q.coprime_iff_not_dvd.mpr (fun d => e (full v r d))
    rw [f,h,mul_one]
    exact ⟨r.trans (mul_comm ..),cop.symm.pow_left _⟩
  exact (e (f.trans (by rw [h,mul_comm];exact r.symm))).elim

#print axioms divisor
#print axioms full
#print axioms part
end
end SigmaOuzel

/-! Split every term into its repeated prime powers and at most one simple prime. -/

namespace SigmaOuzel
noncomputable section
open Finset Function SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}

def Row (n : ℕ) := ∃ p,p.Prime ∧ (body n).Coprime p ∧ n=body n*p

lemma shape (o : Orbit x) (e : body (x i) ≠ x i) : Row (x i) := by
  have v := Nat.zero_lt_of_lt (o.pos i)
  have a : ¬IsSquare (x i) := by
    rintro ⟨b,f⟩
    exact e (full v (p:=1) (b:=b) (by rw [one_mul,sq];exact f) (one_dvd _))
  obtain ⟨p,m,u,pr,_,_,_,r,_,⟨t,g⟩⟩ := normal_form v.ne' (o.ok i) (o.next i) a
  have w : x i=p*(p^t*u)^2 := by rw [r,g,pow_succ,pow_mul,mul_pow];ring
  exact ⟨p,pr,(part v w pr e).2,(part v w pr e).1⟩

lemma big (o : Orbit x) (i : ℕ) : 1 < body (x i) := by
  by_cases e : body (x i) = x i
  · rw [e];exact o.pos _
  obtain ⟨p,q,_,u⟩ := shape o e
  by_contra! w
  have h : 0 < body (x i) := Nat.gcd_pos_of_pos_left _ (Nat.zero_lt_of_lt (o.pos i))
  rw [show body (x i)=1 by omega,one_mul] at u
  exact o.no i (u.symm ▸ q)

lemma succ (o : Orbit x) (i : ℕ) : x (i+1)+1=σ 1 (x i) := by
  rw [o.step]
  have := sigma_ge (o.pos i)
  omega

lemma affine (o : Orbit x) (r : Row (x i)) :
    body (x i)*x (i+1)=σ 1 (body (x i))*x i+price (body (x i)) := by
  obtain ⟨p,h,f,t⟩ := r
  exact ordinary (Nat.zero_lt_of_lt (big o _)) h f t (succ o i)

#print axioms Row
#print axioms shape
#print axioms big
#print axioms succ
#print axioms affine
end
end SigmaOuzel

/-! If the entire term consists of repeated prime powers then its next two labels cannot recur together. -/

namespace SigmaOuzel
noncomputable section
open Finset Function SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}

lemma not_prime (n : ℕ) (u : 0 < n) : ¬(body n).Prime := by
  rw [SigmaPlover.identify u,block]
  have z := positive u
  intro h
  have g : rootOf n = 1 ∨ rootOf n=rootOf n*rad (rootOf n) :=
    (Nat.dvd_prime h).mp (dvd_mul_right _ _)
  have e : rootOf n=1 := by
    rcases g with j|j
    · exact j
    have a : rad (rootOf n)=1 := Nat.eq_of_mul_eq_mul_left z (by rw [mul_one];exact j.symm)
    have b := Nat.radical_eq_one_iff.mp a
    omega
  have v := h.one_lt
  simp [e,rad] at v

lemma evaluate (u : p.Prime) (w : (body n).Coprime p) (z : n=body n*p) :
    σ 1 n = σ 1 (body n)*(p+1) := by
  have t : σ 1 p=p+1 := by
    simpa [sum_range_succ,add_comm] using
      (show σ 1 (p^1)=∑ r∈range (1+1),p^r from sigma_one_apply_prime_pow u)
  calc
    _ = σ 1 (body n*p) := congrArg (σ 1) z
    _ = _ := by rw [isMultiplicative_sigma.map_mul_of_coprime w,t]

lemma forced (o : Orbit x) (v : i < j) (h : body (x i)=body (x j))
    (k : body (x (i+1))=body (x (j+1))) : Row (x i) := by
  apply shape o
  intro e
  have t : body (x j)≠x j := by rw [←h,e];exact (o.increasing v).ne
  obtain ⟨p,q,r,s⟩ := shape o t
  have z := evaluate q r s
  rw [←h,e,←succ o i,←succ o j] at z
  have l : x (j+1) = x (i+1)*(p+1)+p := by
    rw [add_mul,one_mul] at z
    omega
  have m : body (x (i+1)) ∣ x (j+1) := k.symm ▸ divisor (x (j+1))
  rw [l] at m
  have w := (Nat.dvd_add_right (dvd_mul_of_dvd_left (divisor (x (i+1))) (p+1))).mp m
  have y := (Nat.dvd_prime q).mp w
  rcases y with b|b
  · have := big o (i+1);omega
  exact not_prime _ (Nat.zero_lt_of_lt (o.pos (i+1))) (b.symm ▸ q)

#print axioms not_prime
#print axioms evaluate
#print axioms forced
end
end SigmaOuzel

/-! If every initial block returns then every step is an affine step with a simple prime. -/

namespace SigmaOuzel
noncomputable section
open Finset Function SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}

def Returns (c : ℕ → ℕ) := ∀ l,∃ d,0 < d ∧ Match c 0 d l

lemma Returns.at (r : Returns c) (i l : ℕ) : ∃ j,i < j ∧ Match c i j l := by
  obtain ⟨d,u,e⟩ := r (i+l)
  have v := e.drop (d:=i) (l:=l)
  rw [zero_add] at v
  exact ⟨_,by omega,v⟩

lemma Returns.rows (r : Returns (fun j => body (x j))) (o : Orbit x) (i : ℕ) :
    Row (x i) := by
  obtain ⟨j,v,e⟩ := r.at i 2
  have w := e 0 (by decide)
  rw [add_zero,add_zero] at w
  exact forced o v w (e 1 (by decide))

structure Walk (c x : ℕ → ℕ) : Prop where
  pos : ∀ i,0 < c i
  step : ∀ i,c i*x (i+1) = σ 1 (c i)*x i + price (c i)

lemma Returns.walk (r : Returns (fun j => body (x j))) (o : Orbit x) :
    Walk (fun j => body (x j)) x :=
  ⟨fun i => Nat.zero_lt_of_lt (big o i),fun i => affine o (r.rows o i)⟩

lemma Walk.transfer (w : Walk c x) (e : Match c i j d) :
    bottom c i d*x (j+d)=topCoeff c i d*x j+bias c i d := by
  induction d with
  | zero => simp [bottom,topCoeff,bias]
  | succ d ih =>
    have t := ih (e.mono (by omega))
    have u := w.step (j+d)
    rw [←e d (by omega)] at u
    rw [bottom,topCoeff,bias,←add_assoc j,mul_assoc,u,mul_add,
      mul_left_comm (bottom c i d) (σ 1 (c (i+d))),t]
    ring

#print axioms Returns
#print axioms Returns.at
#print axioms Returns.rows
#print axioms Walk
#print axioms Walk.transfer
#print axioms Returns.walk
end
end SigmaOuzel

/-! After cancellation the affine transfer gives a relation between residue differences, even at primes dividing the original denominator. -/

namespace SigmaOuzel
noncomputable section
open Finset Function SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}

def num (c : ℕ → ℕ) (i d : ℕ) :=
  topCoeff c i d / (topCoeff c i d).gcd (bottom c i d)
def den (c : ℕ → ℕ) (i d : ℕ) :=
  bottom c i d / (topCoeff c i d).gcd (bottom c i d)

lemma Walk.bottom_pos (w : Walk c x) (i d : ℕ) : 0 < bottom c i d := by
  induction d with
  | zero => simp [bottom]
  | succ d ih => rw [bottom];exact Nat.mul_pos ih (w.pos _)

lemma Walk.top_pos (w : Walk c x) (i d : ℕ) : 0 < topCoeff c i d := by
  induction d with
  | zero => simp [topCoeff]
  | succ d ih => rw [topCoeff];exact Nat.mul_pos ih (sigma_pos 1 _ (w.pos _).ne')

lemma Walk.diff (w : Walk c x) (e : Match c i j d) :
    num c i d*x j+den c i d*x (i+d)=num c i d*x i+den c i d*x (j+d) := by
  have a := w.transfer e
  have b := w.transfer (Match.refl c i d)
  apply Nat.eq_of_mul_eq_mul_left
    (Nat.gcd_pos_of_pos_right (topCoeff c i d) (w.bottom_pos i d))
  unfold num den
  simp only [mul_add,←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  rw [a,b]
  ring

lemma Walk.back [Fact p.Prime] (w : Walk c x) (e : Match c i j d)
    (v : ¬p ∣ num c i d) :
    (x j : ZMod p)=(x i : ZMod p) +
       (den c i d : ZMod p)*((x (j+d) : ZMod p)-(x (i+d) : ZMod p))/(num c i d : ZMod p) := by
  have h := congrArg (fun r : ℕ => (r:ZMod p)) (w.diff e)
  simp only [Nat.cast_mul,Nat.cast_add] at h
  have g : (num c i d : ZMod p)≠0 := mt (ZMod.natCast_eq_zero_iff ..).mp v
  field_simp
  linear_combination h

#print axioms num
#print axioms den
#print axioms Walk.bottom_pos
#print axioms Walk.top_pos
#print axioms Walk.diff
#print axioms Walk.back
end
end SigmaOuzel

/-! At a return with numerator prime to the modulus, later residues determine earlier residues on the entire longer block. -/

namespace SigmaOuzel
noncomputable section
open Finset Function SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable [Fact p.Prime]

def seen (p : ℕ) [Fact p.Prime] (x c : ℕ → ℕ) (i l : ℕ) : Finset (ZMod p) :=
  univ.filter (fun r => ∃ j,i≤ j ∧ Match c i j l ∧ (x j : ZMod p)=r)

lemma mem_seen {v : ZMod p} : v∈seen p x c i l ↔
    ∃ j,i≤ j ∧ Match c i j l ∧ (x j : ZMod p)=v := by simp [seen]

lemma starts (p : ℕ) [Fact p.Prime] (x c : ℕ → ℕ) (i l : ℕ) :
    (x i : ZMod p)∈seen p x c i l := mem_seen.mpr ⟨i,le_rfl,Match.refl c i l,rfl⟩

lemma Walk.shrink (w : Walk c x) (h : 0 < l) (m : 0 < d)
    (e : Match c i (i+d) l) (u : ¬p ∣ num c i d)
    (unique : ∀ j,i < j → c i=c j → (x j : ZMod p)≠x i) :
    (seen p x c i (d+l)).card < (seen p x c i l).card := by
  let S := (seen p x c i l).erase (x i)
  let f (z : ZMod p) := (x i : ZMod p)+
    (den c i d : ZMod p)*(z-(x (i+d) : ZMod p))/(num c i d : ZMod p)
  have v : seen p x c i (d+l) ⊆ S.image f := by
    intro z a
    obtain ⟨j,b,t,rfl⟩ := mem_seen.mp a
    have k := e.trans t.drop
    have q := k 0 h
    rw [add_zero,add_zero] at q
    have b' : (x (j+d) : ZMod p)∈S :=
      mem_erase.mpr ⟨unique _ (by omega) q,mem_seen.mpr ⟨_,by omega,k,rfl⟩⟩
    exact mem_image.mpr ⟨_,b',(w.back (t.mono (by omega)) u).symm⟩
  exact lt_of_le_of_lt ((card_le_card v).trans card_image_le)
    (card_erase_lt_of_mem (starts p x c i l))

#print axioms seen
#print axioms mem_seen
#print axioms starts
#print axioms Walk.shrink
end
end SigmaOuzel

/-! Each simple prime must divide the reduced numerator at all sufficiently precise returns. -/

namespace SigmaOuzel
noncomputable section
open Finset Function SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable [Fact p.Prime]

theorem Walk.required (w : Walk c x) (i : ℕ)
    (unique : ∀ j,i < j → c i=c j → (x j : ZMod p)≠x i) :
    ∃ l,0 < l ∧ ∀ d,0 < d → Match c i (i+d) l → p ∣ num c i d := by
  let P (n : ℕ) := ∃ l,0 < l ∧ (seen p x c i l).card=n
  have t : ∃ n,P n := ⟨_,1,by decide,rfl⟩
  obtain ⟨l,h,e⟩ := Nat.find_spec t
  refine ⟨l,h,fun d m r => ?_⟩
  by_contra u
  have a := w.shrink h m r u unique
  rw [e] at a
  exact a.not_ge (Nat.find_min' t ⟨_,by omega,rfl⟩)

lemma Returns.unique (r : Returns (fun j => body (x j))) (o : Orbit x)
    (v : (body (x i)).Coprime p) (f : x i=body (x i)*p)
    (j : ℕ) (l : i < j) (m : body (x i)=body (x j)) :
    (x j : ZMod p)≠x i := by
  intro u
  have b : p ∣ x i := ⟨_,f.trans (mul_comm ..)⟩
  have z : p ∣ x j := (ZMod.natCast_eq_zero_iff ..).mp
    (u.trans ((ZMod.natCast_eq_zero_iff ..).mpr b))
  obtain ⟨q,h,_,e⟩ := r.rows o j
  rw [←m] at e
  rw [e] at z
  have d := v.symm.dvd_of_dvd_mul_left z
  have a := (Nat.dvd_prime h).mp d
  have t : p.Prime := Fact.out
  rw [a.resolve_left t.ne_one] at f
  exact (o.increasing l).ne (f.trans e.symm)

theorem Returns.required (r : Returns (fun j => body (x j))) (o : Orbit x)
    (v : (body (x i)).Coprime p) (f : x i=body (x i)*p) :
    ∃ l,0 < l ∧ ∀ d,0 < d → Match (fun j => body (x j)) i (i+d) l →
      p ∣ num (fun j => body (x j)) i d :=
  (r.walk o).required i (r.unique o v f)

#print axioms Walk.required
#print axioms Returns.unique
#print axioms Returns.required
end
end SigmaOuzel

/-! No prefix beginning with a simple prime at a recurrent site can accumulate that prime in its reduced denominator. -/

namespace SigmaOuzel
noncomputable section
open Finset Function SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable [Fact p.Prime]

lemma Walk.reduce (w : Walk c x) (i d : ℕ) :
    (num c i d).Coprime (den c i d) ∧ num c i d ∣ topCoeff c i d ∧
    num c i d*bottom c i d = den c i d*topCoeff c i d := by
  let g := (topCoeff c i d).gcd (bottom c i d)
  have s : g*num c i d=topCoeff c i d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have t : g*den c i d=bottom c i d := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  refine ⟨Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (w.bottom_pos i d)),
    ⟨g,s.symm.trans (mul_comm ..)⟩,?_⟩
  calc
    _ = num c i d*(g*den c i d) := by rw [t]
    _ = den c i d*(g*num c i d) := by ring
    _ = _ := by rw [s]

theorem Returns.no_denominator (r : Returns (fun j => body (x j))) (o : Orbit x)
    (v : (body (x i)).Coprime p) (f : x i=body (x i)*p) (d : ℕ) :
    ¬p ∣ den (fun j => body (x j)) i d := by
  intro t
  have g : p.Prime := Fact.out
  have u : ¬p ∣ num (fun j => body (x j)) i d := by
    intro z
    exact g.not_dvd_one (((Nat.dvd_gcd z t).trans (by rw [((r.walk o).reduce i d).1])))
  obtain ⟨j,m,e⟩ := r.at i (d+1)
  have a := e 0 (by omega)
  rw [add_zero,add_zero] at a
  apply r.unique o v f j m a
  rw [(r.walk o).back (e.mono (Nat.le_succ _)) u,(ZMod.natCast_eq_zero_iff ..).mpr t,
    zero_mul,zero_div,add_zero]

#print axioms Walk.reduce
#print axioms Returns.no_denominator
end
end SigmaOuzel

/-! Every simple prime of a recurrent label sequence must divide a later divisor sum of a repeated factor. -/

namespace SigmaOuzel
noncomputable section
open Finset Function SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}

lemma occurs (g : p.Prime) (h : p ∣ topCoeff c i d) :
    ∃ j,j < d ∧ p ∣ σ 1 (c (i+j)) := by
  induction d with
  | zero => rw [topCoeff] at h;exact (g.not_dvd_one h).elim
  | succ d ih =>
    rw [topCoeff] at h
    rcases g.dvd_mul.mp h with e|e
    · obtain ⟨j,l,t⟩ := ih e
      exact ⟨j,by omega,t⟩
    exact ⟨d,by omega,e⟩

lemma Returns.later (r : Returns (fun j => body (x j))) (o : Orbit x)
    (g : p.Prime) (v : (body (x i)).Coprime p) (f : x i=body (x i)*p) :
    ∃ j,i ≤ j ∧ p ∣ σ 1 (body (x j)) := by
  have : Fact p.Prime := ⟨g⟩
  obtain ⟨l,_,u⟩ := r.required o v f
  obtain ⟨j,a,h⟩ := r.at i l
  have m := u (j-i) (by omega) (by rwa [Nat.add_sub_of_le a.le])
  obtain ⟨b,_,t⟩ := occurs g (m.trans ((r.walk o).reduce _ _).2.1)
  exact ⟨i+b,by omega,t⟩

lemma Returns.arbitrarily_late (r : Returns (fun j => body (x j))) (o : Orbit x)
    (g : p.Prime) (v : (body (x i)).Coprime p) (f : x i=body (x i)*p) (m : ℕ) :
    ∃ j,m ≤ j ∧ p ∣ σ 1 (body (x j)) ∧ p ∣ x (j+1)+1 := by
  obtain ⟨k,_,t⟩ := r.later o g v f
  suffices e : ∃ j,m ≤ j ∧ p ∣ σ 1 (body (x j)) by
    obtain ⟨j,y,h⟩ := e
    obtain ⟨q,a,b,d⟩ := r.rows o j
    exact ⟨j,y,h,by rw [succ o,evaluate a b d];exact dvd_mul_of_dvd_left h _⟩
  suffices z : ∀ b : ℕ,∃ j,b ≤ j ∧ body (x k)=body (x j) by
    obtain ⟨j,y,u⟩ := z m
    exact ⟨j,y,by rwa [←u]⟩
  intro b
  induction b with
  | zero => exact ⟨k,Nat.zero_le _,rfl⟩
  | succ b ih =>
    obtain ⟨j,l,e⟩ := ih
    obtain ⟨j',q,h⟩ := r.at j 1
    have u := h 0 (by decide)
    rw [add_zero,add_zero] at u
    exact ⟨j',by omega,e.trans u⟩

#print axioms occurs
#print axioms Returns.later
#print axioms Returns.arbitrarily_late
end
end SigmaOuzel

/-! A recurrent block with fixed first label has arbitrarily large simple primes already at its starts. -/

namespace SigmaOuzel
noncomputable section
open Finset Function SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}

lemma Returns.late (r : Returns c) (i l m : ℕ) :
    ∃ j,m ≤ j ∧ Match c i j l := by
  induction m with
  | zero => exact ⟨i,Nat.zero_le _,Match.refl c i l⟩
  | succ m ih =>
    obtain ⟨j,w,e⟩ := ih
    obtain ⟨k,s,f⟩ := r.at j l
    exact ⟨k,by omega,e.trans f⟩

theorem Returns.large (r : Returns (fun j => body (x j))) (o : Orbit x) (i l B : ℕ) :
    ∃ j, B < j ∧ Match (fun j => body (x j)) i j l ∧
      ∃ p, p.Prime ∧ B < p ∧ (body (x j)).Coprime p ∧ x j=body (x j)*p := by
  obtain ⟨j,g,v⟩ := r.late i (l+1) (body (x i)*B+B+1)
  obtain ⟨p,t,u,h⟩ := r.rows o j
  refine ⟨_,by omega,v.mono (by omega),p,t,?_,u,h⟩
  have e := v 0 (by omega)
  rw [add_zero,add_zero] at e
  have y : j ≤ x j := o.increasing.id_le j
  change body (x i)=body (x j) at e
  rw [←e] at h
  by_contra! b
  have a := Nat.mul_le_mul_left (body (x i)) b
  exact (show body (x i)*B < j by omega).not_ge ((y.trans h.le).trans a)

lemma size (o : Orbit x) (i : ℕ) : σ 1 (body (x i)) ≤ rootOf (x i)^4 := by
  have r : body (x i) ≤ rootOf (x i)^2 :=
    Nat.gcd_le_right _ (pow_pos (positive (Nat.zero_lt_of_lt (o.pos i))) _)
  exact (sigma_bound _).trans (by rw [show 4=2*2 by decide,pow_mul];exact Nat.pow_le_pow_left r 2)

theorem Returns.unbounded (r : Returns (fun j => body (x j))) (o : Orbit x) (B m : ℕ) :
    ∃ j,m ≤ j ∧ B < rootOf (x j) := by
  obtain ⟨i,_,_,p,t,v,u,h⟩ := r.large o 0 1 (B^4)
  obtain ⟨j,g,w,_⟩ := r.arbitrarily_late o t u h m
  have d := Nat.le_of_dvd (sigma_pos 1 _ (Nat.ne_of_gt (Nat.zero_lt_of_lt (big o j)))) w
  exact ⟨j,g,(Nat.pow_lt_pow_iff_left (by decide : (4:ℕ)≠0)).mp
    (v.trans_le (d.trans (size o j)))⟩

#print axioms Returns.late
#print axioms Returns.large
#print axioms size
#print axioms Returns.unbounded
end
end SigmaOuzel

/-! Every suffix of a bounded ratio word has an initial block occurring nowhere later. -/

namespace SigmaOuzel
noncomputable section
open Finset Function SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}

lemma shift (o : Orbit x) (a : ℕ) : Orbit (fun i => x (a+i)) :=
  ⟨fun _ => o.pos _,fun _ => o.no _,fun _ => o.ok _,fun i => (Nat.add_assoc a i 1) ▸ o.step (a+i)⟩

lemma lift (o : Orbit x) (r : Returns (repeats x a)) : Returns (chunks x a) := by
  intro l
  obtain ⟨d,u,m⟩ := r l
  refine ⟨d,u,fun i j => ?_⟩
  rw [SigmaPlover.project o,SigmaPlover.project o,m i j]

def Isolated (w : ℕ → ℕ) := ∃ l,0 < l ∧ ∀ d,0 < d → ∃ j,j < l ∧ w j≠w (d+j)

lemma isolate (s : ¬Returns c) : Isolated c := by
  unfold Returns at s
  push Not at s
  obtain ⟨l,g⟩ := s
  refine ⟨l+1,by omega,fun d v => ?_⟩
  by_contra! h
  apply g d v
  intro t u
  rw [zero_add]
  exact h t (by omega)

theorem separate (o : Orbit x) (a : ℕ) (h : ∀ i,repeats x a i ≤ B) :
    Isolated (repeats x a) := by
  apply isolate
  intro r
  obtain ⟨j,_,t⟩ := (lift o r).unbounded (shift o a) B 0
  exact t.not_ge (h j)

theorem direct (n : ℕ) (hn : 1 < n)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i,Squarefree (x i)) ∨ ∀ a B : ℕ,(∀ i,repeats x a i ≤ B) → Isolated (repeats x a) := by
  intro x
  by_cases done : ∃ i,Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  exact Or.inr fun a _ h => separate o a h

#print axioms shift
#print axioms lift
#print axioms Isolated
#print axioms isolate
#print axioms separate
#print axioms direct
end
end SigmaOuzel
