import SigmaTernPaper

/-! The same two primes occur at positive density in the numerators and denominators of short intervals. -/

/-! If large drops are absent within a block, every selected upward step forces a cumulative gain. -/

namespace SigmaGull
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {h : ℕ → ℤ}

def Drop (h : ℕ → ℤ) (k i j : ℕ) :=
  ∃ a b,i ≤ a ∧ a ≤ b ∧ b ≤ j ∧ h b+k < h a

def Rise (h : ℕ → ℤ) (y : ℕ → ℕ) (p D k : ℕ) :=
  ∀ n,y n=p → h n+D+k ≤ h (n+1)

lemma count_step (y : ℕ → ℕ) (p n : ℕ) :
    count y (n+1) p=count y n p+(if y n=p then 1 else 0) := by
  by_cases t : y n=p <;> simp [count,range_add_one,filter_insert,t]

lemma gain (r : Rise h y p D k) (n i : ℕ) (u : ¬Drop h k i (i+n)) :
    ∃ a,i ≤ a ∧ a ≤ i+n ∧
      h i+(D:ℤ)*((count y (i+n) p:ℤ)-count y i p) ≤ h a := by
  induction n with
  | zero => exact ⟨i,le_rfl,by simp⟩
  | succ n ih =>
    rw [←Nat.add_assoc] at u ⊢
    obtain ⟨a,b,l,d⟩ := ih (fun ⟨x,z,m,e,t,f⟩ => u ⟨x,z,m,e,by omega,f⟩)
    rw [count_step]
    by_cases g : y (i+n)=p
    · have v : h a ≤ h (i+n)+k :=
        le_of_not_gt (fun t => u ⟨a,i+n,b,l,by omega,t⟩)
      have q := r _ g
      refine ⟨i+n+1,by omega,le_rfl,?_⟩
      simp only [g, ↓reduceIte]
      rw [Nat.cast_add,Nat.cast_one,add_sub_right_comm,mul_add,mul_one]
      omega
    simp only [g, ↓reduceIte,add_zero]
    exact ⟨a,b,by omega,d⟩

#print axioms Drop
#print axioms Rise
#print axioms count_step
#print axioms gain
end
end SigmaGull

/-! A block without a large drop pays for all its selected rises except a fixed endpoint error. -/

namespace SigmaGull
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {h : ℕ → ℤ}

lemma count_le (y : ℕ → ℕ) (p i n : ℕ) :
    count y (i+n) p ≤ count y i p+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←Nat.add_assoc,count_step]
    split <;> omega

lemma cost (r : Rise h y p D k) (v : h i ≤ h (i+R)+T) :
    h i+(D:ℤ)*count y (i+R) p ≤ h (i+R)+(D:ℤ)*count y i p+k+
      ((D:ℤ)*R+T)*(if Drop h k i (i+R) then 1 else 0) := by
  by_cases d : Drop h k i (i+R)
  · simp only [d, ↓reduceIte,mul_one]
    have g : (count y (i+R) p : ℤ) ≤ count y i p+(R:ℤ) := by
      exact_mod_cast count_le y p i R
    have u := mul_le_mul_of_nonneg_left g (show (0:ℤ) ≤ D by positivity)
    rw [mul_add] at u
    omega
  simp only [d, ↓reduceIte,mul_zero,add_zero]
  obtain ⟨a,b,l,t⟩ := gain r R i d
  have e : h a ≤ h (i+R)+k := le_of_not_gt
    (fun u => d ⟨a,i+R,b,l,le_rfl,u⟩)
  rw [mul_sub] at t
  omega

def falls (h : ℕ → ℤ) (k R m : ℕ) :=
  ((range m).filter (fun j => Drop h k (R*j) (R*j+R))).card

lemma falls_step (h : ℕ → ℤ) (k R m : ℕ) :
    (falls h k R (m+1) : ℤ)=falls h k R m+
      (if Drop h k (R*m) (R*m+R) then (1:ℤ) else 0) := by
  by_cases t : Drop h k (R*m) (R*m+R) <;> simp [falls,range_add_one,filter_insert,t]

#print axioms count_le
#print axioms cost
#print axioms falls
#print axioms falls_step
end
end SigmaGull

/-! Telescoping over disjoint equal blocks forces many large drops to offset frequent rises. -/

namespace SigmaGull
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {h : ℕ → ℤ}

lemma bill (r : Rise h y p D k) (v : ∀ i,h i ≤ h (i+R)+T) (m : ℕ) :
    h 0+(D:ℤ)*count y (R*m) p ≤
      h (R*m)+(k:ℤ)*m+((D:ℤ)*R+T)*falls h k R m := by
  induction m with
  | zero => simp [count,falls]
  | succ m ih =>
    have e := cost r (v (R*m))
    rw [falls_step,Nat.mul_succ,Nat.cast_succ]
    linarith only [ih,e]

theorem compensate (r : Rise h y p (k+3) k) (v : ∀ i,h i ≤ h (i+R)+T)
    (e : m ≤ count y (R*m) p) (a : -(m:ℤ) ≤ h 0) (b : h (R*m) ≤ m) :
    m ≤ ((k+3)*R+T)*falls h k R m := by
  have t := bill r v m
  have g := Nat.mul_le_mul_left (k+3) e
  have u : ((k+3:ℕ):ℤ)*m ≤ ((k+3:ℕ):ℤ)*count y (R*m) p := by exact_mod_cast g
  have z : (m:ℤ) ≤ (((k+3:ℕ):ℤ)*R+T)*falls h k R m := by
    push_cast at t u ⊢
    linarith only [t,u,a,b]
  exact_mod_cast z

#print axioms bill
#print axioms compensate
end
end SigmaGull

/-! Relate rises and drops at the sampled positions to the reduced product on the underlying interval. -/

namespace SigmaGull
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {h : ℕ → ℤ}

def level (c : ℕ → ℕ) (p : ℕ) (f : ℕ → ℕ) (n : ℕ) := height c p 0 (f n)

lemma diff (w : Walk c x) (p : ℕ) (f : ℕ → ℕ) (e : f i ≤ f j) :
    level c p f j=level c p f i+height c p (f i) (f j-f i) := by
  have u := height_add w p (f i) (f j-f i)
  rw [Nat.add_sub_of_le e] at u
  exact u

lemma rising (a : Steps c S (k+k+3) L f y) (w : Walk c x) (p : ℕ) :
    Rise (level c p f) y p (k+3) k := by
  intro n e
  have t := a.large n
  rw [e] at t
  rw [diff (j:=n+1) w p f (a.strict (Nat.lt_succ_self n)).le]
  omega

lemma cap (a : Steps c S K L f y) (w : Walk c x) (g : ∀ j,c j ≤ B) (p i R : ℕ) :
    level c p f i ≤ level c p f (i+R)+(B^2*(L*R):ℕ) := by
  rw [diff w p f (a.strict.monotone (Nat.le_add_right i R))]
  have e := seq_le a.gap i R
  have l := height_bound w g p (f i) (f (i+R)-f i)
  have u := Nat.mul_le_mul_left (B^2) (show f (i+R)-f i ≤ L*R by omega)
  omega

lemma ceiling (w : Walk c x) (u : p.Prime) (e : den c 0 n ≤ 2^m) :
    height c p 0 n ≤ m := by
  by_contra! h
  have a : m+1 ≤ (den c 0 n).factorization p := by rw [valuation w];omega
  have t := (u.pow_dvd_iff_le_factorization (den_pos w _ _).ne').mpr a
  have z := (Nat.pow_le_pow_left u.two_le (m+1)).trans
    ((Nat.le_of_dvd (den_pos w _ _) t).trans e)
  rw [pow_succ] at z
  have := pow_pos (by decide : 0 < (2:ℕ)) m
  omega

#print axioms level
#print axioms diff
#print axioms rising
#print axioms cap
#print axioms ceiling
end
end SigmaGull

/-! Every long enough controlled prefix admits two distinct labels of positive frequency. -/

namespace SigmaGull
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {h : ℕ → ℤ}

lemma pair_counts (a : Steps c S K L f y) (w : Walk c x) (g : ∀ j,c j ≤ B)
    (e : 0 < m) (lo : ∀ p ∈ S,-(m:ℤ) ≤ level c p f 0)
    (hi : ∀ p ∈ S,level c p f (rate B L S*m) ≤ m) : Both y S (rate B L S) m := by
  let R := rate B L S
  have r : S.card ≤ R := by
    have := rate_le B L S
    unfold R
    omega
  obtain ⟨p,v,h⟩ := many a.small r m
  by_contra o
  have b : R*m ≤ count y (R*m) p+S.card*m := by
    apply few a.small
    intro q t ne
    by_contra! j
    exact o ⟨p,v,q,t,ne.symm,h,j.le⟩
  have l : -(m:ℤ) ≤ height c p 0 (f 0) := lo p v
  have q : height c p 0 (f (R*m)) ≤ m := hi p v
  have z := a.mass w g p (R*m)
  have t : ((R*m:ℕ):ℤ) - count y (R*m) p ≤ ((S.card*m:ℕ):ℤ) := by omega
  have u := mul_le_mul_of_nonneg_left t (by positivity : (0:ℤ) ≤ (B^2*L+1:ℕ))
  have r' : R*m = (B^2*L+1)*(S.card*m)+3*m := by unfold R rate;ring
  have z' := congrArg (fun n : ℕ => (n:ℤ)) r'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at z' z u
  omega

def GoodSample (c : ℕ → ℕ) (f y : ℕ → ℕ) (R p m : ℕ) :=
  -(m:ℤ) ≤ level c p f 0 ∧ level c p f (R*m) ≤ m ∧ m ≤ count y (R*m) p

#print axioms pair_counts
#print axioms GoodSample
end
end SigmaGull

/-! The same two primes supply many rises and satisfy the endpoint bounds for arbitrarily long sampled prefixes. -/

namespace SigmaGull
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {h : ℕ → ℤ}

def Joint (c f y : ℕ → ℕ) (R p q T : ℕ) :=
  ∃ m,T ≤ m ∧ GoodSample c f y R p m ∧ GoodSample c f y R q m

theorem frequent (a : Steps c (Nat.primesLE B) K L f y) (w : Walk c x)
    (g : ∀ j,c j ≤ B) (u : Mild c) :
    ∃ p ∈ Nat.primesLE B,∃ q ∈ Nat.primesLE B,p ≠ q ∧
      ∀ T,Joint c f y (rate B L (Nat.primesLE B)) p q T := by
  let S := Nat.primesLE B
  let R := rate B L S
  refine pair_pin (P:=fun T p q => Joint c f y R p q T) ?_
    (fun _ _ _ _ b ⟨m,t,h⟩ => ⟨m,b.trans t,h⟩)
  intro T
  obtain ⟨m,v,t⟩ := u (1+L*R) (T+B^2*f 0+f 0)
  have d : f (R*m) ≤ (1+L*R)*m := by
    have o := seq_le a.gap 0 (R*m)
    rw [zero_add] at o
    rw [Nat.add_mul,one_mul,Nat.mul_assoc]
    omega
  have lo (p) (_ : p ∈ S) : -(m:ℤ) ≤ level c p f 0 := by
    unfold level
    have := height_bound w g p 0 (f 0)
    omega
  have hi (p) (z : p ∈ S) : level c p f (R*m) ≤ m :=
    ceiling w (Nat.mem_primesLE.mp z).2 (t _ d)
  obtain ⟨p,b,q,n,h,y',z⟩ := pair_counts a w g (by omega : 0 < m) lo hi
  exact ⟨p,b,q,n,h,m,by omega,⟨lo p b,hi p b,y'⟩,⟨lo q n,hi q n,z⟩⟩

#print axioms Joint
#print axioms frequent
end
end SigmaGull

/-! Every sufficiently large drop contains a short subinterval with a prescribed prime power in the numerator. -/

namespace SigmaGull
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {h : ℕ → ℤ}

lemma numerator (w : Walk c x) (p i d : ℕ) :
    (num c i d).factorization p = (-height c p i d).toNat := by
  unfold num height
  rw [Nat.factorization_div (Nat.gcd_dvd_left ..),
    Nat.factorization_gcd (w.top_pos i d).ne' (w.bottom_pos i d).ne',
    Finsupp.tsub_apply,Finsupp.inf_apply]
  omega

lemma up (w : Walk c x) (v : p.Prime) (e : height c p i d + k < 0) :
    p^(k+1) ∣ num c i d := by
  have b : 0 < num c i d :=
    Nat.div_pos (Nat.gcd_le_left _ (w.top_pos i d))
      (Nat.gcd_pos_of_pos_left _ (w.top_pos i d))
  apply (v.pow_dvd_iff_le_factorization b.ne').mpr
  rw [numerator w]
  omega

def Back (c : ℕ → ℕ) (p k i j : ℕ) :=
  ∃ a d,i ≤ a ∧ 0 < d ∧ a+d ≤ j ∧ p^(k+1) ∣ num c a d

lemma back (w : Walk c x) (v : p.Prime) (s : StrictMono f)
    (h : Drop (level c p f) k i j) : Back c p k (f i) (f j) := by
  obtain ⟨a,b,u,l,t,e⟩ := h
  have g : a < b := by
    apply lt_of_le_of_ne l
    intro q
    rw [q] at e
    omega
  have q := s g
  rw [diff w p f q.le] at e
  refine ⟨f a,f b-f a,s.monotone u,by omega,?_,up w v (by omega)⟩
  rw [Nat.add_sub_of_le q.le]
  exact s.monotone t

#print axioms numerator
#print axioms up
#print axioms Back
#print axioms back
end
end SigmaGull

/-! A positive fraction of disjoint blocks contains numerator powers and a positive fraction of individual steps contains denominator powers. -/

namespace SigmaGull
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {h : ℕ → ℤ}

def boxes (c f : ℕ → ℕ) (p k R m : ℕ) :=
  ((range m).filter (fun j => Back c p k (f (R*j)) (f (R*(j+1))))).card

def singles (c f : ℕ → ℕ) (p k R m : ℕ) :=
  ((range (R*m)).filter (fun n => p^(k+1) ∣ den c (f n) (f (n+1)-f n))).card

lemma cover (w : Walk c x) (v : p.Prime) (s : StrictMono f) (k R m : ℕ) :
    falls (level c p f) k R m ≤ boxes c f p k R m := by
  apply Finset.card_le_card
  intro j e
  obtain ⟨l,t⟩ := mem_filter.mp e
  refine mem_filter.mpr ⟨l,?_⟩
  rw [Nat.mul_succ]
  exact back w v s t

lemma witness_steps (a : Steps c (Nat.primesLE B) (k+k+3) L f y)
    (w : Walk c x) (R m p : ℕ) :
    count y (R*m) p ≤ singles c f p k R m := by
  apply Finset.card_le_card
  intro n e
  obtain ⟨l,t⟩ := mem_filter.mp e
  refine mem_filter.mpr ⟨l,?_⟩
  rw [←t]
  exact (pow_dvd_pow _ (show k+1 ≤ k+k+3+1 by omega)).trans (a.power w n)

def BothWays (c f : ℕ → ℕ) (k R C p m : ℕ) :=
  m ≤ singles c f p k R m ∧ m ≤ C*boxes c f p k R m

theorem ways (a : Steps c (Nat.primesLE B) (k+k+3) L f y) (w : Walk c x)
    (g : ∀ j,c j ≤ B) (v : p.Prime) (u : GoodSample c f y R p m) :
    BothWays c f k R ((k+3)*R+B^2*(L*R)) p m := by
  have e := compensate (rising a w p) (fun i => cap a w g p i R) u.2.2 u.1 u.2.1
  exact ⟨u.2.2.trans (witness_steps a w R m p),
    e.trans (Nat.mul_le_mul_left _ (cover w v a.strict k R m))⟩

#print axioms boxes
#print axioms singles
#print axioms cover
#print axioms witness_steps
#print axioms BothWays
#print axioms ways
end
end SigmaGull

/-! Two distinct fixed primes satisfy both high-power tests on the same sampled prefixes for every exponent. -/

namespace SigmaGull
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {h : ℕ → ℤ}

def Prepared (c : ℕ → ℕ) (B K p q : ℕ) :=
  ∃ L f y,Steps c (Nat.primesLE B) K L f y ∧
    ∀ T,Joint c f y (rate B L (Nat.primesLE B)) p q T

def Together (c : ℕ → ℕ) (p q k : ℕ) :=
  ∃ L R C : ℕ,∃ f : ℕ → ℕ,StrictMono f ∧ (∀ i,f (i+1) ≤ f i+L) ∧
    ∀ T,∃ m ≥ T,BothWays c f k R C p m ∧ BothWays c f k R C q m

def Dual (c : ℕ → ℕ) (B : ℕ) :=
  ∃ p ∈ Nat.primesLE B,∃ q ∈ Nat.primesLE B,p ≠ q ∧ ∀ k,Together c p q k

theorem dual (w : Walk c x) (g : ∀ j,c j ≤ B) (e : Escape c)
    (u : Mild c) : Dual c B := by
  have a (K) : ∃ p ∈ Nat.primesLE B,∃ q ∈ Nat.primesLE B,p ≠ q ∧ Prepared c B K p q := by
    obtain ⟨L,f,y,t⟩ := steps w g e K
    obtain ⟨p,b,q,d,v,r⟩ := frequent t w g u
    exact ⟨p,b,q,d,v,L,f,y,t,r⟩
  obtain ⟨p,b,q,d,v,r⟩ := pair_pin (P:=fun K p q => Prepared c B K p q) a
    (fun _ _ _ _ l ⟨L,f,y,t,h⟩ => ⟨L,f,y,t.weaken l,h⟩)
  refine ⟨p,b,q,d,v,fun k => ?_⟩
  obtain ⟨L,f,y,t,h⟩ := r (k+k+3)
  let R := rate B L (Nat.primesLE B)
  refine ⟨L,R,(k+3)*R+B^2*(L*R),f,t.strict,t.gap,fun T => ?_⟩
  obtain ⟨m,s,z,l⟩ := h T
  exact ⟨m,s,ways t w g (Nat.mem_primesLE.mp b).2 z,ways t w g (Nat.mem_primesLE.mp d).2 l⟩

theorem tail_dual (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (d : B^4 < x a)
    (v : Mild (chunks x a)) : Dual (chunks x a) (B^2) :=
  dual (walk_tail o h d) (fun j => (SigmaPlover.tail o h d j).2.1) (any_start o h) v

#print axioms Prepared
#print axioms Together
#print axioms Dual
#print axioms dual
#print axioms tail_dual
end
end SigmaGull
