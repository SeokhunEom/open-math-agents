import SigmaPuffinPaper

/-! One prime with linear growth or two primes in disjoint intervals at every depth. -/

/-! A large denominator contains a high prime power on the bounded prime support. -/

namespace SigmaTern
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}

lemma support (w : Walk c x) (g : ∀ j,c j ≤ B) (a : p.Prime)
    (v : p ∣ bottom c i d) : p ≤ B := by
  induction d with
  | zero => exact (a.not_dvd_one v).elim
  | succ d ih =>
    rw [bottom] at v
    rcases a.dvd_mul.mp v with u|u
    · exact ih u
    exact (Nat.le_of_dvd (w.pos _) u).trans (g _)

lemma small (u : 0 < n) (t : ∀ p,p.Prime → p ∣ n → p ≤ B)
    (g : ∀ p ∈ Nat.primesLE B,n.factorization p ≤ k) :
    n ∣ B.factorial^k := by
  apply (Nat.factorization_le_iff_dvd u.ne' (pow_pos (Nat.factorial_pos B) k).ne').mp
  intro p
  by_cases h : p.Prime
  · by_cases v : p ∣ n
    · have b := t p h v
      have y := (h.dvd_iff_one_le_factorization (Nat.factorial_pos B).ne').mp
        (h.dvd_factorial.mpr b)
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      exact (g p (Nat.mem_primesLE.mpr ⟨b,h⟩)).trans (Nat.le_mul_of_pos_right _ y)
    rw [Nat.factorization_eq_zero_of_not_dvd v]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ h]
  exact Nat.zero_le _

theorem deep (w : Walk c x) (g : ∀ j,c j ≤ B)
    (l : B.factorial^k < den c i d) :
    ∃ p ∈ Nat.primesLE B,k < (den c i d).factorization p := by
  by_contra! h
  apply l.not_ge
  apply Nat.le_of_dvd (pow_pos (Nat.factorial_pos B) k)
  apply small (den_pos w i d) _ h
  intro p a v
  exact support w g a (v.trans (show den c i d ∣ bottom c i d from
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..)))

#print axioms support
#print axioms small
#print axioms deep
end
end SigmaTern

/-! Use the difference of two valuations to track the exponent in the denominator. -/

namespace SigmaTern
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}

def height (c : ℕ → ℕ) (p i d : ℕ) : ℤ :=
  ((bottom c i d).factorization p : ℤ) - ((topCoeff c i d).factorization p : ℤ)

lemma valuation (w : Walk c x) (p i d : ℕ) :
    (den c i d).factorization p = (height c p i d).toNat := by
  unfold den height
  rw [Nat.factorization_div (Nat.gcd_dvd_right ..),
    Nat.factorization_gcd (w.top_pos i d).ne' (w.bottom_pos i d).ne',
    Finsupp.tsub_apply,Finsupp.inf_apply]
  omega

lemma height_add (w : Walk c x) (p i d : ℕ) :
    height c p 0 (i+d) = height c p 0 i + height c p i d := by
  obtain ⟨a,b⟩ := cut c i d
  unfold height
  rw [b,a,Nat.factorization_mul (w.bottom_pos _ _).ne' (w.bottom_pos _ _).ne',
    Nat.factorization_mul (w.top_pos _ _).ne' (w.top_pos _ _).ne',
    Finsupp.add_apply,Finsupp.add_apply]
  omega

lemma height_bound (w : Walk c x) (g : ∀ j,c j ≤ B) (p i d : ℕ) :
    -((B^2*d:ℕ) : ℤ) ≤ height c p i d := by
  induction d with
  | zero => simp [height,bottom,topCoeff]
  | succ d ih =>
    have v := (Nat.factorization_lt p (sigma_pos 1 _ (w.pos (i+d)).ne').ne').le.trans
      ((sigma_bound _).trans (Nat.pow_le_pow_left (g _) 2))
    unfold height at *
    rw [bottom,topCoeff,Nat.factorization_mul (w.bottom_pos _ _).ne' (w.pos _).ne',
      Nat.factorization_mul (w.top_pos _ _).ne' (sigma_pos 1 _ (w.pos _).ne').ne',
      Finsupp.add_apply,Finsupp.add_apply,Nat.mul_succ]
    omega

#print axioms height
#print axioms valuation
#print axioms height_add
#print axioms height_bound
end
end SigmaTern

/-! Partition the tail into short intervals labeled by primes with high exponents in the reduced denominator. -/

namespace SigmaTern
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}

structure Steps (c : ℕ → ℕ) (S : Finset ℕ) (k L : ℕ) (f y : ℕ → ℕ) : Prop where
  small : ∀ n, y n ∈ S
  strict : StrictMono f
  gap : ∀ n,f (n+1) ≤ f n+L
  large : ∀ n,(k:ℤ) < height c (y n) (f n) (f (n+1)-f n)

theorem steps (w : Walk c x) (g : ∀ j,c j ≤ B) (e : Escape c) (k : ℕ) :
    ∃ L f y,Steps c (Nat.primesLE B) k L f y := by
  obtain ⟨A,L,h⟩ := e (B.factorial^k)
  have z (i : ℕ) : ∃ d p, 0 < d ∧ d ≤ L ∧ p ∈ Nat.primesLE B ∧
      (k:ℤ) < height c p (A+i) d := by
    obtain ⟨d,l,u⟩ := h (A+i) (by omega)
    obtain ⟨p,v,t⟩ := deep w g u
    rw [valuation w] at t
    refine ⟨d,p,?_,l,v,by omega⟩
    by_contra! b
    rw [show d=0 by omega] at t
    simp [height,topCoeff,bottom] at t
  choose d p a b q t using z
  let F : ℕ → ℕ := Nat.rec 0 (fun _ j => j+d j)
  have s (n) : A+F (n+1)=A+F n+d (F n) := (Nat.add_assoc _ _ _).symm
  refine ⟨L,fun n => A+F n,fun n => p (F n),fun n => q _,?_,?_,?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    simp only [s]
    exact Nat.lt_add_of_pos_right (a _)
  · intro n
    simp only [s]
    exact Nat.add_le_add_left (b _) _
  · intro n
    simp only [s,Nat.add_sub_cancel_left]
    exact t _

#print axioms Steps
#print axioms steps
end
end SigmaTern

/-! Most labels cannot coincide unless their prime has a large cumulative exponent. -/

namespace SigmaTern
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}

def count (y : ℕ → ℕ) (n p : ℕ) := ((range n).filter (fun i => y i=p)).card

lemma Steps.mass (a : Steps c S k L f y) (w : Walk c x) (g : ∀ j,c j ≤ B) (p n : ℕ) :
    height c p 0 (f 0) + n ≤ height c p 0 (f n) +
      ((B^2*L+1:ℕ) : ℤ)*((n:ℤ)-count y n p) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have e := a.strict (Nat.lt_succ_self n)
    have t := height_add w p (f n) (f (n+1)-f n)
    rw [Nat.add_sub_of_le e.le] at t
    rw [t]
    by_cases h : y n=p
    · have b := a.large n
      rw [h] at b
      have v : count y (n+1) p=count y n p+1 := by
        simp [count,range_add_one,filter_insert,h]
      rw [v]
      push_cast
      push_cast at ih
      rw [show (n:ℤ)+1-((count y n p:ℤ)+1)=(n:ℤ)-count y n p by omega]
      omega
    have v : count y (n+1) p=count y n p := by
      simp [count,range_add_one,filter_insert,h]
    have u := a.gap n
    have d := Nat.mul_le_mul_left (B^2) (show f (n+1)-f n ≤ L by omega)
    have l := height_bound w g p (f n) (f (n+1)-f n)
    rw [v,Nat.cast_succ,show (n:ℤ)+1-count y n p=(n:ℤ)-count y n p+1 by omega,
      mul_add,mul_one]
    omega

#print axioms count
#print axioms Steps.mass
end
end SigmaTern

/-! If only one label occurs at least m times, the total number of other labels is bounded. -/

namespace SigmaTern
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}

lemma many (s : ∀ n,y n ∈ S) (r : S.card ≤ R) (m : ℕ) :
    ∃ p ∈ S,m ≤ count y (R*m) p := by
  apply Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
  · exact fun i _ => s i
  · exact ⟨y 0,s 0⟩
  · rw [card_range]
    exact Nat.mul_le_mul_right m r

lemma few (s : ∀ n,y n ∈ S) (g : ∀ q ∈ S,q ≠ p → count y n q ≤ m) :
    n ≤ count y n p+S.card*m := by
  have h : ∀ j ∈ S.erase p,count y n j ≤ m :=
    fun j u => g j (mem_erase.mp u).2 (mem_erase.mp u).1
  have e : ∑ j ∈ S.erase p,count y n j ≤ S.card*m := calc
    _ ≤ ∑ _j ∈ S.erase p,m := Finset.sum_le_sum h
    _ = (S.erase p).card*m := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset ..))
  have v : ∑ j ∈ S.erase p,count y n j = ((range n).filter (fun i => ¬y i=p)).card := by
    unfold count
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp only [mem_erase,s,and_true,ne_eq]
  rw [v] at e
  have t := Finset.card_filter_add_card_filter_not (s:=range n) (fun i => y i=p)
  rw [card_range] at t
  unfold count
  omega

lemma grow (h : n ≤ m) (y : ℕ → ℕ) (p : ℕ) :
    count y n p ≤ count y m p :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

#print axioms many
#print axioms few
#print axioms grow
end
end SigmaTern

/-! A single frequent label at each sufficiently large sample size must eventually be the same label. -/

namespace SigmaTern
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}

def Both (y : ℕ → ℕ) (S : Finset ℕ) (R m : ℕ) :=
  ∃ p ∈ S,∃ q ∈ S,p ≠ q ∧ m ≤ count y (R*m) p ∧ m ≤ count y (R*m) q

lemma dominant (s : ∀ n,y n ∈ S) (r : S.card+2 ≤ R)
    (g : ∀ m,T ≤ m → ¬Both y S R m) (h : 0 < T) :
    ∃ p ∈ S,∀ m,T ≤ m → R*m ≤ count y (R*m) p+S.card*m := by
  obtain ⟨p,u,v⟩ := many s (show S.card ≤ R by omega) T
  have b (m) (l : T ≤ m) (e : m ≤ count y (R*m) p) :
      R*m ≤ count y (R*m) p+S.card*m := by
    refine few s (fun q t ne => ?_)
    by_contra! z
    exact g m l ⟨p,u,q,t,ne.symm,e,z.le⟩
  refine ⟨p,u,fun m t => b m t ?_⟩
  induction m, t using Nat.le_induction with
  | base => exact v
  | succ n t ih =>
    have k := b n t ih
    have a := Nat.mul_le_mul_right n r
    rw [Nat.add_mul] at a
    exact (show n+1 ≤ count y (R*n) p by omega).trans
      (grow (Nat.mul_le_mul_left R (Nat.le_succ n)) y p)

lemma split (s : ∀ n,y n ∈ S) (r : S.card+2 ≤ R) :
    (∀ T,∃ m,T ≤ m ∧ Both y S R m) ∨
    ∃ p ∈ S,∃ T,∀ m,T ≤ m → R*m ≤ count y (R*m) p+S.card*m := by
  by_cases h : ∀ T,∃ m,T ≤ m ∧ Both y S R m
  · exact Or.inl h
  push Not at h
  obtain ⟨T,g⟩ := h
  obtain ⟨p,h,u⟩ := dominant s r (T:=T+1) (fun m e => g m (by omega)) (by omega)
  exact Or.inr ⟨p,h,_,u⟩

#print axioms Both
#print axioms dominant
#print axioms split
end
end SigmaTern

/-! Interpolate cumulative heights from a sequence of sample points with bounded gaps. -/

namespace SigmaTern
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}

lemma between (s : StrictMono f) (h : f T ≤ n) :
    ∃ m,T ≤ m ∧ f m ≤ n ∧ n < f (m+1) := by
  have g (i) : i ≤ f i := s.id_le _
  let P := fun i => f i ≤ n
  let m := Nat.findGreatest P n
  have e : T ≤ n := (g T).trans h
  have y : f m ≤ n := Nat.findGreatest_spec (P:=P) e h
  refine ⟨m,?_,y,?_⟩
  · exact le_of_not_gt (fun l => Nat.findGreatest_is_greatest (P:=P) l e h)
  apply lt_of_not_ge
  exact fun l => Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self m)
    ((g _).trans l) l

lemma seq_le (v : ∀ j, f (j+1) ≤ f j+L) (i n : ℕ) :
    f (i+n) ≤ f i+L*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←add_assoc,Nat.mul_succ,←add_assoc]
    exact (v _).trans (Nat.add_le_add_right ih _)

def Fast (c : ℕ → ℕ) (p : ℕ) :=
  ∃ C A : ℕ,∀ n,A ≤ n → n ≤ C*(den c 0 n).factorization p

lemma fast (w : Walk c x) (g : ∀ j,c j ≤ B) (s : StrictMono f)
    (gap : ∀ j, f (j+1) ≤ f j+L)
    (u : ∀ m, T ≤ m → (2:ℤ)*m ≤ height c p 0 (f m)) : Fast c p := by
  refine ⟨f 0+2*L,f (T+B^2*L+1),fun n e => ?_⟩
  obtain ⟨m,h,b,a⟩ := between s e
  have q := gap m
  have v := u m (by omega)
  have l := height_bound w g p (f m) (n-f m)
  have t := height_add w p (f m) (n-f m)
  rw [Nat.add_sub_of_le b] at t
  have d := Nat.mul_le_mul_left (B^2) (show n-f m ≤ L by omega)
  have y : m ≤ (den c 0 n).factorization p := by rw [valuation w];omega
  have o := seq_le gap 0 (m+1)
  rw [zero_add] at o
  have z := Nat.mul_le_mul_left L (show m+1 ≤ 2*m by omega)
  have r := Nat.le_mul_of_pos_right (f 0) (show 0 < m by omega)
  apply le_trans _ (Nat.mul_le_mul_left (f 0+2*L) y)
  rw [Nat.add_mul,Nat.mul_comm 2 L,Nat.mul_assoc]
  omega

#print axioms between
#print axioms seq_le
#print axioms Fast
#print axioms fast
end
end SigmaTern

/-! An eventually dominant label gives a linear lower bound on its denominator exponent. -/

namespace SigmaTern
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}

def rate (B L : ℕ) (S : Finset ℕ) := (B^2*L+1)*S.card+3

lemma rate_le (B L : ℕ) (S : Finset ℕ) : S.card+2 ≤ rate B L S := by
  unfold rate
  have := Nat.le_mul_of_pos_left S.card (show 0 < B^2*L+1 by omega)
  omega

lemma Steps.linear (a : Steps c S k L f y) (w : Walk c x) (g : ∀ j,c j ≤ B)
    (h : ∀ m,T ≤ m → rate B L S*m ≤ count y (rate B L S*m) p+S.card*m) :
    Fast c p := by
  let R := rate B L S
  have r : 0 < R := by have := rate_le B L S;unfold R;omega
  refine fast (f:=fun m => f (R*m)) (L:=L*R)
    (T:=T+(-height c p 0 (f 0)).toNat) w g
    (fun i j u => a.strict (Nat.mul_lt_mul_of_pos_left u r)) ?_ ?_
  · intro j
    rw [Nat.mul_succ]
    exact seq_le a.gap (R*j) R
  intro m e
  have v := a.mass w g p (R*m)
  have b : R*m ≤ count y (R*m) p+S.card*m := h m (by omega)
  have t : ((R*m:ℕ):ℤ) - count y (R*m) p ≤ ((S.card*m:ℕ):ℤ) := by omega
  have u := mul_le_mul_of_nonneg_left t (by positivity : (0:ℤ) ≤ (B^2*L+1:ℕ))
  have z : R*m = (B^2*L+1)*(S.card*m)+3*m := by unfold R rate;ring
  have z' := congrArg (fun n : ℕ => (n:ℤ)) z
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at z' v u
  omega

#print axioms rate
#print axioms rate_le
#print axioms Steps.linear
end
end SigmaTern

/-! Pin the same two labels through arbitrarily large finite tests. -/

namespace SigmaTern
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}

lemma pin {P : ℕ → ℕ → Prop}
    (g : ∀ n,∃ p ∈ S,P n p) (u : ∀ i j p,i ≤ j → P j p → P i p) :
    ∃ p ∈ S,∀ n,P n p := by
  induction S using Finset.induction_on with
  | empty => obtain ⟨p,v,_⟩ := g 0;exact (notMem_empty _ v).elim
  | @insert p S _ ih =>
    by_cases h : ∀ n,P n p
    · exact ⟨p,mem_insert_self ..,h⟩
    push Not at h
    obtain ⟨a,t⟩ := h
    have b (n) : ∃ q ∈ S,P n q := by
      obtain ⟨q,v,f⟩ := g (max n a)
      rcases mem_insert.mp v with e|e
      · subst q
        exact (t (u _ _ _ (le_max_right ..) f)).elim
      exact ⟨q,e,u _ _ _ (le_max_left ..) f⟩
    obtain ⟨q,v,f⟩ := ih b
    exact ⟨q,mem_insert_of_mem v,f⟩

lemma pair_pin {P : ℕ → ℕ → ℕ → Prop}
    (g : ∀ n,∃ p ∈ S,∃ q ∈ S,p ≠ q ∧ P n p q)
    (u : ∀ i j p q,i ≤ j → P j p q → P i p q) :
    ∃ p ∈ S,∃ q ∈ S,p ≠ q ∧ ∀ n,P n p q := by
  obtain ⟨p,v,b⟩ := pin (P:=fun n p => ∃ q ∈ S,p ≠ q ∧ P n p q) g
    (fun i j p e ⟨q,a,l,r⟩ => ⟨q,a,l,u i j p q e r⟩)
  obtain ⟨q,a,h⟩ := pin (P:=fun n q => p ≠ q ∧ P n p q) b
    (fun i j q e ⟨l,r⟩ => ⟨l,u i j p q e r⟩)
  exact ⟨p,v,q,a,(h 0).1,fun n => (h n).2⟩

lemma Steps.weaken (s : Steps c S k L f y) (e : l ≤ k) : Steps c S l L f y :=
  ⟨s.small,s.strict,s.gap,fun n => lt_of_le_of_lt (by exact_mod_cast e) (s.large n)⟩

#print axioms pin
#print axioms pair_pin
#print axioms Steps.weaken
end
end SigmaTern

/-! Unless a single prime grows at linear speed, two fixed primes occur on a positive fraction of short disjoint intervals at every depth. -/

namespace SigmaTern
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}

def Sample (y : ℕ → ℕ) (R p q T : ℕ) := ∃ m,T ≤ m ∧
  m ≤ count y (R*m) p ∧ m ≤ count y (R*m) q

def Rich (c : ℕ → ℕ) (B k p q : ℕ) :=
  ∃ L f y,Steps c (Nat.primesLE B) k L f y ∧
    ∀ T,Sample y (rate B L (Nat.primesLE B)) p q T

def Two (c : ℕ → ℕ) (B : ℕ) :=
  ∃ p ∈ Nat.primesLE B,∃ q ∈ Nat.primesLE B,p ≠ q ∧ ∀ k,Rich c B k p q

theorem one_depth (w : Walk c x) (g : ∀ j,c j ≤ B) (e : Escape c)
    (h : ∀ p ∈ Nat.primesLE B,¬Fast c p) (k : ℕ) :
    ∃ p ∈ Nat.primesLE B,∃ q ∈ Nat.primesLE B,p ≠ q ∧ Rich c B k p q := by
  obtain ⟨L,f,y,a⟩ := steps w g e k
  let R := rate B L (Nat.primesLE B)
  rcases split a.small (rate_le B L _) with b|⟨p,v,T,t⟩
  · have o (T) : ∃ p ∈ Nat.primesLE B,∃ q ∈ Nat.primesLE B,p ≠ q ∧ Sample y R p q T := by
      obtain ⟨m,u,p,v,q,t,l,z⟩ := b T
      exact ⟨p,v,q,t,l,m,u,z⟩
    obtain ⟨p,v,q,t,l,r⟩ := pair_pin (P:=fun T p q => Sample y R p q T) o
      (fun _ _ _ _ a ⟨m,b,z⟩ => ⟨m,a.trans b,z⟩)
    exact ⟨p,v,q,t,l,L,f,y,a,r⟩
  exact (h p v (a.linear w g t)).elim

theorem choice (w : Walk c x) (g : ∀ j,c j ≤ B) (e : Escape c) :
    (∃ p ∈ Nat.primesLE B,Fast c p) ∨ Two c B := by
  apply or_iff_not_imp_left.mpr
  intro h
  push Not at h
  exact pair_pin (P:=fun k p q => Rich c B k p q) (one_depth w g e h)
    (fun _ _ _ _ u ⟨L,f,y,a,b⟩ => ⟨L,f,y,a.weaken u,b⟩)

#print axioms Sample
#print axioms Rich
#print axioms Two
#print axioms one_depth
#print axioms choice
end
end SigmaTern

/-! Express the conclusion by disjoint blocks and ordinary prime powers, without auxiliary heights. -/

namespace SigmaTern
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}

def Blocks (c : ℕ → ℕ) (p q k : ℕ) :=
  ∃ L R : ℕ,∃ f : ℕ → ℕ,StrictMono f ∧ (∀ n,f (n+1) ≤ f n+L) ∧
    ∀ T,∃ m ≥ T,∃ E F : Finset ℕ,E ⊆ range (R*m) ∧ F ⊆ range (R*m) ∧
      Disjoint E F ∧ m ≤ E.card ∧ m ≤ F.card ∧
      (∀ n ∈ E,p^k ∣ den c (f n) (f (n+1)-f n)) ∧
      (∀ n ∈ F,q^k ∣ den c (f n) (f (n+1)-f n))

lemma Steps.power (a : Steps c (Nat.primesLE B) k L f y) (w : Walk c x) (n : ℕ) :
    y n^(k+1) ∣ den c (f n) (f (n+1)-f n) := by
  apply ((Nat.mem_primesLE.mp (a.small n)).2.pow_dvd_iff_le_factorization
    (den_pos w _ _).ne').mpr
  rw [valuation w]
  have := a.large n
  omega

lemma Rich.blocks (w : Walk c x) (h : Rich c B k p q) (t : p ≠ q) :
    Blocks c p q (k+1) := by
  obtain ⟨L,f,y,a,v⟩ := h
  let R := rate B L (Nat.primesLE B)
  refine ⟨L,R,f,a.strict,a.gap,fun T => ?_⟩
  obtain ⟨m,g,b,u⟩ := v T
  refine ⟨m,g,(range (R*m)).filter (fun i => y i=p),
    (range (R*m)).filter (fun i => y i=q),filter_subset ..,filter_subset ..,?_,b,u,?_,?_⟩
  · exact Finset.disjoint_left.mpr (fun n e h =>
      t ((mem_filter.mp e).2.symm.trans (mem_filter.mp h).2))
  · intro n r
    rw [←(mem_filter.mp r).2]
    exact a.power w n
  · intro n r
    rw [←(mem_filter.mp r).2]
    exact a.power w n

#print axioms Blocks
#print axioms Steps.power
#print axioms Rich.blocks
end
end SigmaTern

/-! A subexponential sequence of prefix bounds rules out the alternative of a fixed prime with linear growth. -/

namespace SigmaTern
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}

def Mild (c : ℕ → ℕ) :=
  ∀ H T : ℕ,∃ m > T, ∀ i ≤ H*m,den c 0 i ≤ 2^m

lemma Mild.excludes (h : Mild c) (w : Walk c x) (u : p.Prime) :
    ¬Fast c p := by
  rintro ⟨C,A,g⟩
  obtain ⟨m,e,v⟩ := h (C+1) A
  have d := Nat.le_mul_of_pos_left m (by omega : 0 < C+1)
  have b := g ((C+1)*m) (by omega)
  have y : m+1 ≤ (den c 0 ((C+1)*m)).factorization p := by
    by_contra! t
    have := Nat.mul_le_mul_left C (show (den c 0 ((C+1)*m)).factorization p ≤ m by omega)
    have g' := b.trans this
    rw [Nat.add_mul,one_mul] at g'
    omega
  have t := (u.pow_dvd_iff_le_factorization (den_pos w _ _).ne').mpr y
  have z := (Nat.pow_le_pow_left u.two_le (m+1)).trans
    ((Nat.le_of_dvd (den_pos w _ _) t).trans (v _ le_rfl))
  rw [pow_succ] at z
  have := pow_pos (by decide : 0 < (2:ℕ)) m
  omega

def TwoPrimes (c : ℕ → ℕ) (B : ℕ) :=
  ∃ p ∈ Nat.primesLE B,∃ q ∈ Nat.primesLE B,p ≠ q ∧ ∀ k,Blocks c p q (k+1)

theorem alternative (w : Walk c x) (g : ∀ j,c j ≤ B) (e : Escape c) :
    (∃ p ∈ Nat.primesLE B,Fast c p) ∨ TwoPrimes c B := by
  refine (choice w g e).imp_right ?_
  rintro ⟨p,u,q,v,t,a⟩
  exact ⟨p,u,q,v,t,fun k => (a k).blocks w t⟩

theorem mild (w : Walk c x) (g : ∀ j,c j ≤ B) (e : Escape c)
    (h : Mild c) : TwoPrimes c B :=
  (alternative w g e).resolve_left
    (fun ⟨_,v,t⟩ => h.excludes w (Nat.mem_primesLE.mp v).2 t)

#print axioms Mild
#print axioms Mild.excludes
#print axioms TwoPrimes
#print axioms alternative
#print axioms mild
end
end SigmaTern

/-! Application to the denominators in any sufficiently late bounded tail. -/

namespace SigmaTern
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}

theorem tail (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (d : B^4 < x a) :
    (∃ p ∈ Nat.primesLE (B^2),Fast (chunks x a) p) ∨ TwoPrimes (chunks x a) (B^2) :=
  alternative (walk_tail o h d) (fun j => (SigmaPlover.tail o h d j).2.1) (any_start o h)

theorem slow_tail (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (d : B^4 < x a)
    (v : Mild (chunks x a)) : TwoPrimes (chunks x a) (B^2) :=
  mild (walk_tail o h d) (fun j => (SigmaPlover.tail o h d j).2.1) (any_start o h) v

#print axioms tail
#print axioms slow_tail
end
end SigmaTern
