import SigmaGullPaper

/-! Every high denominator interval in the selected partition ends in a follower change at the same prime. Under slow prefix growth this happens for two fixed primes on a positive proportion of blocks. -/

/- If two late primes differ in a letter, the discrepancy in the prime orders is inherited by the full terms. -/

namespace SigmaLapwing
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaExtension (Orbit Match bottom topCoeff sigma_bound sigma_ge)
open SigmaPlover (body repeats chunks)
open SigmaOuzel (Walk num den)
open SigmaPuffin (Separate)
open SigmaTern (Mild Fast height valuation height_add)
variable {d h r' U V J W q : ℕ}

structure Tracks (x c : ℕ → ℕ) (B : ℕ) : Prop where
  pos : ∀ i,0< x i
  bound : ∀ i,c i≤ B
  read : ∀ i,∀ p : ℕ,p.Prime → p≤ B → (x i).factorization p=(c i).factorization p

def Changes (c : ℕ → ℕ) (i j p : ℕ) :=
  (c i).factorization p≠(c j).factorization p

lemma witness (w : Walk c x) (t : Tracks x c B) (g : c i≠c j) :
    ∃ p∈Nat.primesLE B,Changes c i j p := by
  by_contra! h
  apply g
  have a := w.pos i
  have b := w.pos j
  apply Nat.factorization_inj a.ne' b.ne'
  ext p
  by_cases e : p∈Nat.primesLE B
  · exact not_ne_iff.mp (h p e)
  by_cases pr : p.Prime
  · have k : B< p := lt_of_not_ge (fun l => e (Nat.mem_primesLE.mpr ⟨l,pr⟩))
    rw [Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt a ((t.bound i).trans_lt k)),
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt b ((t.bound j).trans_lt k))]
  simp [Nat.factorization_eq_zero_of_not_prime _ pr]

lemma lift (pr : p.Prime) (u : 0< U) (v : 0< V) (e : U≡V [MOD p^K])
    (d : U.factorization p≠V.factorization p) :
    K ≤ min (U.factorization p) (V.factorization p) := by
  have z (i : ℕ) (h : i≤ K) : i≤ U.factorization p ↔ i≤ V.factorization p := by
    rw [←pr.pow_dvd_iff_le_factorization u.ne',←pr.pow_dvd_iff_le_factorization v.ne']
    exact e.dvd_iff (pow_dvd_pow p h)
  by_contra! w
  have := z (min (U.factorization p) (V.factorization p)+1) w
  omega

#print axioms Tracks
#print axioms Changes
#print axioms witness
#print axioms lift
end
end SigmaLapwing

/- The prime distinguishing two different followers must occur at high order in the reduced denominator when the starting residues agree. -/

namespace SigmaLapwing
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaExtension (Orbit Match bottom topCoeff sigma_bound sigma_ge)
open SigmaPlover (body repeats chunks)
open SigmaOuzel (Walk num den)
open SigmaPuffin (Separate)
open SigmaTern (Mild Fast height valuation height_add)
variable {d h r' U V J W q : ℕ}

def Fork (c : ℕ → ℕ) (i j d p k : ℕ) :=
  Match c i j d ∧ Changes c (i+d) (j+d) p ∧ k<(den c i d).factorization p

lemma deep (w : Walk c x) (t : Tracks x c B) (f : Match c i j d)
    (a : x i≡x j [MOD B.factorial^(k+B)]) (e : Changes c (i+d) (j+d) p)
    (v : p∈Nat.primesLE B) : k<(den c i d).factorization p := by
  obtain ⟨l,r⟩ := Nat.mem_primesLE.mp v
  have b : den c i d*x (i+d) ≡ den c i d*x (j+d) [MOD p^(k+B)] := by
    have y := a.of_dvd (pow_dvd_pow_of_dvd (r.dvd_factorial.mpr l) (k+B))
    apply (y.symm.mul_left (num c i d)).add_left_cancel
    rw [w.diff f]
  have z := SigmaPuffin.den_pos w i d
  have u := t.pos (i+d)
  have s := t.pos (j+d)
  have m := lift r (Nat.mul_pos z u) (Nat.mul_pos z s) b
  rw [Nat.factorization_mul z.ne' u.ne',Nat.factorization_mul z.ne' s.ne',
    Finsupp.add_apply,Finsupp.add_apply,t.read _ _ r l,t.read _ _ r l] at m
  have j₀ := (Nat.factorization_lt p (w.pos (i+d)).ne').trans_le (t.bound _)
  unfold Changes at e
  omega

lemma first (h : c (i+d) ≠ c (j+d)) :
    ∃ n≤ d, Match c i j n ∧ c (i+n)≠c (j+n) := by
  have a : ∃ n,c (i+n) ≠ c (j+n) := ⟨d,h⟩
  refine ⟨Nat.find a,Nat.find_min' a h,?_,Nat.find_spec a⟩
  intro n t
  exact not_ne_iff.mp (Nat.find_min a t)

lemma force (w : Walk c x) (t : Tracks x c B)
    (a : x i≡x j [MOD B.factorial^(k+B)]) (h : c (i+d) ≠ c (j+d)) :
    ∃ n≤ d,∃ p∈Nat.primesLE B,Fork c i j n p k := by
  obtain ⟨n,l,g,y⟩ := first h
  obtain ⟨p,s,f⟩ := witness w t y
  exact ⟨n,l,p,s,g,f,deep w t g a f s⟩

#print axioms Fork
#print axioms deep
#print axioms first
#print axioms force
end
end SigmaLapwing

/- Two representatives per residue class give a common upper bound on the length of a fork. Both representatives can be required to start past an arbitrary cutoff. -/

namespace SigmaLapwing
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaExtension (Orbit Match bottom topCoeff sigma_bound sigma_ge)
open SigmaPlover (body repeats chunks)
open SigmaOuzel (Walk num den)
open SigmaPuffin (Separate)
open SigmaTern (Mild Fast height valuation height_add)
variable {d h r' U V J W q : ℕ}

lemma two (s : Separate c) (v : 0< M) (J : ℕ) (x : ℕ → ℕ) :
    ∃ L,∀ i≥ L,∃ j≥ J,j< i ∧ x i≡x j [MOD M] ∧ ∃ d≤ L,c (i+d)≠c (j+d) := by
  let f (i : ℕ) : Fin M := ⟨x i%M,Nat.mod_lt _ v⟩
  have g (r : Fin M) : ∃ L,∀ i≥ L,f i=r →
      ∃ j≥ J,j< i ∧ f i=f j ∧ ∃ d≤ L,c (i+d)≠c (j+d) := by
    by_cases e : ∀ K,∃ i≥ K,f i=r
    · obtain ⟨a,u,p⟩ := e J
      obtain ⟨b,w,q⟩ := e (a+1)
      have l : ∃ d,c (a+d)≠c (b+d) := by
        by_contra! y
        exact s a b w (fun _ t _ => y t)
      obtain ⟨d,t⟩ := l
      refine ⟨b+d+1,fun i l h => ?_⟩
      by_cases k : c (i+d)=c (a+d)
      · exact ⟨b,by omega,by omega,h.trans q.symm,d,by omega,k.trans_ne t⟩
      exact ⟨a,u,by omega,h.trans p.symm,d,by omega,k⟩
    push Not at e
    obtain ⟨L,t⟩ := e
    exact ⟨L,fun i u p => (t i u p).elim⟩
  choose N a using g
  obtain ⟨K,t⟩ := (univ.image N).exists_le
  refine ⟨K,fun i l => ?_⟩
  have b := t (N (f i)) (mem_image_of_mem N (mem_univ _))
  obtain ⟨j,h,r,e,d,k,q⟩ := a (f i) i (b.trans l) rfl
  exact ⟨j,h,r,congrArg Fin.val e,d,k.trans b,q⟩

def Branch (c : ℕ → ℕ) (B : ℕ) :=
  ∀ k J : ℕ,∃ L,∀ i≥ L,∃ j≥ J,j< i ∧ ∃ d≤ L,∃ p∈Nat.primesLE B,Fork c i j d p k

theorem every (w : Walk c x) (t : Tracks x c B) (s : Separate c) : Branch c B := by
  intro k J
  obtain ⟨L,u⟩ := two s (pow_pos (Nat.factorial_pos B) (k+B)) J x
  refine ⟨L,fun i h => ?_⟩
  obtain ⟨j,l,r,f,d,y,z⟩ := u i h
  obtain ⟨n,a,p,b,g⟩ := force w t f z
  exact ⟨j,l,r,n,a.trans y,p,b,g⟩

#print axioms two
#print axioms Branch
#print axioms every
end
end SigmaLapwing

/- Form an infinite partition into short blocks. On every block the labeling prime distinguishes actual followers and occurs to high order in the reduced denominator. -/

namespace SigmaLapwing
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaExtension (Orbit Match bottom topCoeff sigma_bound sigma_ge)
open SigmaPlover (body repeats chunks)
open SigmaOuzel (Walk num den)
open SigmaPuffin (Separate)
open SigmaTern (Mild Fast height valuation height_add)
variable {d h r' U V J W q : ℕ}
open SigmaTern (Steps rate Sample count rate_le pair_pin)
variable {f : ℕ → ℕ}

def Marks (c : ℕ → ℕ) (k : ℕ) (f y : ℕ → ℕ) :=
  ∀ n : ℕ,∃ j≥ k,j< f n ∧ Fork c (f n) j (f (n+1)-f n) (y n) k

lemma Marks.weaken (z : Marks c k f y) (l : n≤ k) : Marks c n f y := by
  intro m
  obtain ⟨j,b,e,a,d,v⟩ := z m
  exact ⟨j,l.trans b,e,a,d,l.trans_lt v⟩

theorem pick (w : Walk c x) (e : Branch c B) (k : ℕ) :
    ∃ L f y,Steps c (Nat.primesLE B) k L f y ∧ Marks c k f y := by
  obtain ⟨L,h⟩ := e k k
  have z (i : ℕ) : ∃ d p, 0 < d ∧ d ≤ L ∧ p ∈ Nat.primesLE B ∧
      (k:ℤ) < height c p (L+i) d ∧ ∃ j≥ k,j< L+i ∧ Fork c (L+i) j d p k := by
    obtain ⟨j,v,r,d,l,p,b,u⟩ := h (L+i) (by omega)
    have t := u.2.2
    rw [valuation w] at t
    refine ⟨d,p,?_,l,b,by omega,j,v,r,u⟩
    by_contra! a
    rw [show d=0 by omega] at t
    simp [height,topCoeff,bottom] at t
  choose d p a b q t z' using z
  let F : ℕ → ℕ := Nat.rec 0 (fun _ j => j+d j)
  have s (n) : L+F (n+1)=L+F n+d (F n) := (Nat.add_assoc _ _ _).symm
  refine ⟨L,fun n => L+F n,fun n => p (F n),⟨fun n => q _,?_,?_,?_⟩,?_⟩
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
  intro n
  simp only [s,Nat.add_sub_cancel_left]
  exact z' _

#print axioms Marks
#print axioms Marks.weaken
#print axioms pick
end
end SigmaLapwing

/- Unless a single prime grows at linear speed, two fixed primes label a positive fraction of genuine forks simultaneously, at every depth. -/

namespace SigmaLapwing
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaExtension (Orbit Match bottom topCoeff sigma_bound sigma_ge)
open SigmaPlover (body repeats chunks)
open SigmaOuzel (Walk num den)
open SigmaPuffin (Separate)
open SigmaTern (Mild Fast height valuation height_add)
variable {d h r' U V J W q : ℕ}
open SigmaTern (Steps rate Sample count rate_le pair_pin)
variable {f : ℕ → ℕ}

def Frequent (c : ℕ → ℕ) (B k p q : ℕ) :=
  ∃ L f y,Steps c (Nat.primesLE B) k L f y ∧ Marks c k f y ∧
    ∀ T,Sample y (rate B L (Nat.primesLE B)) p q T

def Twin (c : ℕ → ℕ) (B : ℕ) :=
  ∃ p ∈ Nat.primesLE B,∃ q ∈ Nat.primesLE B,p≠q ∧ ∀ k,Frequent c B k p q

lemma fixed (w : Walk c x) (g : ∀ j,c j ≤ B) (e : Branch c B)
    (h : ∀ p ∈ Nat.primesLE B,¬Fast c p) (k : ℕ) :
    ∃ p ∈ Nat.primesLE B,∃ q ∈ Nat.primesLE B,p ≠ q ∧ Frequent c B k p q := by
  obtain ⟨L,f,y,a,z⟩ := pick w e k
  let R := rate B L (Nat.primesLE B)
  rcases SigmaTern.split a.small (rate_le B L _) with b|⟨p,v,T,t⟩
  · have o (T) : ∃ p ∈ Nat.primesLE B,∃ q ∈ Nat.primesLE B,p ≠ q ∧ Sample y R p q T := by
      obtain ⟨m,u,p,v,q,t,l,z⟩ := b T
      exact ⟨p,v,q,t,l,m,u,z⟩
    obtain ⟨p,v,q,t,l,r⟩ := pair_pin (P:=fun T p q => Sample y R p q T) o
      (fun _ _ _ _ a ⟨m,b,z⟩ => ⟨m,a.trans b,z⟩)
    exact ⟨p,v,q,t,l,L,f,y,a,z,r⟩
  exact (h p v (a.linear w g t)).elim

theorem choice (w : Walk c x) (t : Tracks x c B) (s : Separate c) :
    (∃ p ∈ Nat.primesLE B,Fast c p) ∨ Twin c B := by
  apply or_iff_not_imp_left.mpr
  intro h
  push Not at h
  exact pair_pin (P:=fun k p q => Frequent c B k p q) (fixed w t.bound (every w t s) h)
    (fun _ _ _ _ u ⟨L,f,y,a,b,r⟩ => ⟨L,f,y,a.weaken u,b.weaken u,r⟩)

theorem pair (w : Walk c x) (t : Tracks x c B) (s : Separate c) (h : Mild c) :
    Twin c B :=
  (choice w t s).resolve_left (fun ⟨_,u,k⟩ => h.excludes w (Nat.mem_primesLE.mp u).2 k)

#print axioms Frequent
#print axioms Twin
#print axioms fixed
#print axioms choice
#print axioms pair
end
end SigmaLapwing

/- The same two primes have actual follower changes on many denominator intervals and large numerator powers at the same scales. -/

namespace SigmaLapwing
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaExtension (Orbit Match bottom topCoeff sigma_bound sigma_ge)
open SigmaPlover (body repeats chunks)
open SigmaOuzel (Walk num den)
open SigmaPuffin (Separate)
open SigmaTern (Mild Fast height valuation height_add)
variable {d h r' U V J W q : ℕ}
open SigmaTern (Steps rate Sample count rate_le pair_pin)
variable {f : ℕ → ℕ}
open SigmaGull (Joint BothWays ways)

def Chosen (c : ℕ → ℕ) (B K p q : ℕ) :=
  ∃ L f y,Steps c (Nat.primesLE B) K L f y ∧ Marks c K f y ∧
    ∀ T,Joint c f y (rate B L (Nat.primesLE B)) p q T

def Double (c : ℕ → ℕ) (k p q : ℕ) :=
  ∃ L R C : ℕ,∃ f y : ℕ → ℕ, StrictMono f ∧ (∀ i,f (i+1)≤ f i+L) ∧ Marks c k f y ∧
    ∀ T,∃ m≥ T,m≤ count y (R*m) p ∧ m≤ count y (R*m) q ∧
      BothWays c f k R C p m ∧ BothWays c f k R C q m

def JointForks (c : ℕ → ℕ) (B : ℕ) :=
  ∃ p ∈ Nat.primesLE B,∃ q ∈ Nat.primesLE B,p≠q ∧ ∀ k,Double c k p q

theorem together (w : Walk c x) (t : Tracks x c B) (s : Separate c)
    (u : Mild c) : JointForks c B := by
  have a (K) : ∃ p ∈ Nat.primesLE B,∃ q ∈ Nat.primesLE B,p ≠ q ∧ Chosen c B K p q := by
    obtain ⟨L,f,y,z,r⟩ := pick w (every w t s) K
    obtain ⟨p,b,q,d,v,h⟩ := SigmaGull.frequent z w t.bound u
    exact ⟨p,b,q,d,v,L,f,y,z,r,h⟩
  obtain ⟨p,b,q,d,v,r⟩ := pair_pin (P:=fun K p q => Chosen c B K p q) a
    (fun _ _ _ _ l ⟨L,f,y,z,g,h⟩ => ⟨L,f,y,z.weaken l,g.weaken l,h⟩)
  refine ⟨p,b,q,d,v,fun k => ?_⟩
  obtain ⟨L,f,y,z,g,h⟩ := r (k+k+3)
  let R := rate B L (Nat.primesLE B)
  refine ⟨L,R,(k+3)*R+B^2*(L*R),f,y,z.strict,z.gap,g.weaken (by omega),fun T => ?_⟩
  obtain ⟨m,l,j,o⟩ := h T
  exact ⟨m,l,j.2.2,o.2.2,ways z w t.bound (Nat.mem_primesLE.mp b).2 j,
    ways z w t.bound (Nat.mem_primesLE.mp d).2 o⟩

#print axioms Chosen
#print axioms Double
#print axioms JointForks
#print axioms together
end
end SigmaLapwing

/- During every sufficiently late bounded-ratio tail, the full terms and the repeated prime powers have exactly the same small prime orders. -/

namespace SigmaLapwing
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaExtension (Orbit Match bottom topCoeff sigma_bound sigma_ge)
open SigmaPlover (body repeats chunks)
open SigmaOuzel (Walk num den)
open SigmaPuffin (Separate)
open SigmaTern (Mild Fast height valuation height_add)
variable {d h r' U V J W q : ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma

lemma track (o : Orbit x) (h : ∀ i,repeats x s i≤ B) (z : B^4< x s) :
    Tracks (fun i => x (s+i)) (chunks x s) (B^2) := by
  refine ⟨fun i => Nat.zero_lt_of_lt (o.pos _),fun i => (SigmaPlover.tail o h z i).2.1,?_⟩
  intro i p pr l
  obtain ⟨a,_,_,⟨q,r,t,_,u⟩,_⟩ := SigmaPlover.tail o h z i
  have k : ¬p ∣ q := fun e =>
    (l.trans_lt t).ne ((Nat.prime_dvd_prime_iff_eq pr r).mp e)
  rw [u,Nat.factorization_mul (Nat.zero_lt_of_lt a).ne' r.ne_zero,
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd k,add_zero]

theorem late (o : Orbit x) (h : ∀ i,repeats x s i≤ B) (z : B^4< x s) :
    Branch (chunks x s) (B^2) ∧
    ((∃ p ∈ Nat.primesLE (B^2),Fast (chunks x s) p) ∨ Twin (chunks x s) (B^2)) ∧
    (Mild (chunks x s) → JointForks (chunks x s) (B^2)) := by
  have w := SigmaPuffin.walk_tail o h z
  have t := track o h z
  have r := SigmaPuffin.separate_tail o h
  exact ⟨every w t r,choice w t r,together w t r⟩

theorem direct (n : ℕ) (hn : 1 < n)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i,Squarefree (x i)) ∨ ∀ s B,(∀ i,repeats x s i≤ B) → B^4< x s →
      Branch (chunks x s) (B^2) ∧
      ((∃ p ∈ Nat.primesLE (B^2),Fast (chunks x s) p) ∨ Twin (chunks x s) (B^2)) ∧
      (Mild (chunks x s) → JointForks (chunks x s) (B^2)) := by
  intro x
  by_cases done : ∃ i,Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  exact Or.inr fun _ _ h z => late o h z

#print axioms track
#print axioms late
#print axioms direct
end
end SigmaLapwing
