import SigmaAlphabetCostsPaper

/-! Arithmetic necessary conditions on cofactor letters allowing arbitrarily long constant runs. -/

/-! At any repeated ordinary letter, the divisor sum is neither zero nor one modulo a prime of that letter. -/

namespace SigmaAlphabetRuns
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
open SigmaAlphabetCosts

def Loop (n : ℕ) := ∀ p : ℕ,p.Prime → p ∣ n →
  ¬p ∣ σ 1 n ∧ ¬σ 1 n ≡ 1 [MOD p]

lemma loop_of_row (r : Row n) (e : body (σ 1 n-1)=body n) (z : 1 < n) :
    Loop (body n) := by
  obtain ⟨q,u,v,f⟩ := r
  intro p g w
  have d : p ∣ σ 1 n-1 := w.trans (e ▸ divisor (σ 1 n-1))
  have h : σ 1 n ≡ 1 [MOD p] :=
    ((Nat.modEq_iff_dvd' (show 1 ≤ σ 1 n by have := sigma_ge z;omega)).mpr d).symm
  rw [evaluate u v f] at h
  refine ⟨fun l => g.not_dvd_one ((h.dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_left l _)),?_⟩
  intro t
  have y : q+1 ≡ 0+1 [MOD p] := by simpa using ((t.mul_right (q+1)).symm.trans h)
  have b := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 y)
  exact g.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left w v) b

theorem loop (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (d : B^4 < x a)
    (e : chunks x a i=chunks x a (i+1)) : Loop (chunks x a i) := by
  obtain ⟨q,u,_,v,f⟩ := (SigmaPlover.tail o h d i).2.2.2.1
  apply loop_of_row ⟨q,u,v,f⟩ _ (o.pos (a+i))
  unfold chunks at e
  rw [←Nat.add_assoc,o.step] at e
  exact e.symm

theorem Loop.no_power (h : Loop n) : ¬IsPrimePow n := by
  intro t
  obtain ⟨p,k,g,e,f⟩ := (isPrimePow_nat_iff _).mp t
  subst n
  apply (h p g (dvd_pow_self _ e.ne')).2
  rw [sigma_one_apply_prime_pow g,sum_range_succ',pow_zero]
  have b : p ∣ ∑ i ∈ range k,p^(i+1) :=
    Finset.dvd_sum (fun i _ => dvd_pow_self _ (Nat.succ_ne_zero i))
  simpa using (Nat.modEq_zero_iff_dvd.mpr b).add_right 1

#print axioms Loop
#print axioms loop_of_row
#print axioms loop
#print axioms Loop.no_power
end
end SigmaAlphabetRuns

/-! Obstructions for a two-letter tail and for three nonintegral letters. Repeated letters cannot be prime powers. -/

namespace SigmaAlphabetRuns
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
open SigmaAlphabetCosts

lemma power_nonintegral (g : IsPrimePow n) : ¬n ∣ σ 1 n := by
  obtain ⟨p,k,h,l,r⟩ := (isPrimePow_nat_iff _).mp g
  subst n
  intro f
  have t := (dvd_pow_self p l.ne').trans f
  rw [sigma_one_apply_prime_pow h,sum_range_succ',pow_zero] at t
  have v : p ∣ ∑ i ∈ range k,p^(i+1) :=
    Finset.dvd_sum (fun i _ => dvd_pow_self _ (Nat.succ_ne_zero i))
  exact h.not_dvd_one ((Nat.dvd_add_right v).mp t)

lemma binary (s : Separate c) (e : ∀ n,c n=a ∨ c n=b) :
    ∃ n,c n=c (n+1) := by
  by_contra! h
  have t (i : ℕ) : c i=c (i+2) := by
    have u := e i
    have v := e (i+1)
    have w := e (i+2)
    have g := h i
    have y := h (i+1)
    grind
  apply s 0 2 (by decide)
  intro l i _
  rw [zero_add,add_comm 2 i,t i]

lemma Shape_loop (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (d : B^4 < x a)
    (g : Nonintegral (chunks x a)) (u : Mild (chunks x a))
    (s : Shape (chunks x a) p q w) : Loop p := by
  obtain ⟨i,z⟩ := s.runs (rules o h d) g u 1
  have e := z 0 (by decide)
  rw [add_zero] at e
  have f := loop o h d (e.trans (z 1 (by decide)).symm)
  rwa [e] at f

#print axioms power_nonintegral
#print axioms binary
#print axioms Shape_loop
end
end SigmaAlphabetRuns

/-! Arbitrarily long constant stretches realize all finite initial blocks with arbitrarily large simple primes. -/

namespace SigmaAlphabetRuns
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
open SigmaAlphabetCosts

theorem patches (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (d : B^4 < x a)
    (r : ∀ K,∃ i,Flat (chunks x a) b i (K+1)) :
    Admits (fun _ => b) := by
  intro k R
  let t := b*R+1
  obtain ⟨i,e⟩ := r (t+k)
  have f (j) := (SigmaPlover.tail o h d j).2.2.2.1
  choose q w using f
  refine ⟨fun j => x (a+(i+(t+j))),fun j => q (i+(t+j)),fun j l => ?_⟩
  obtain ⟨u,_,v,m⟩ := w (i+(t+j))
  rw [e (t+j) (by omega)] at m v
  refine ⟨m,u,?_,v,?_⟩
  · have z : a+(i+(t+j)) ≤ x (a+(i+(t+j))) := o.increasing.id_le _
    by_contra! y
    have g := Nat.mul_le_mul_left b y
    unfold t at *
    omega
  dsimp only
  rw [←Nat.add_assoc t j 1,←Nat.add_assoc i,←Nat.add_assoc a]
  exact SigmaOuzel.succ o _

lemma Loop.coprime (z : Loop n) : n.Coprime (σ 1 n) := by
  apply Nat.coprime_of_dvd
  intro p v e
  exact (z p v e).1

#print axioms patches
#print axioms Loop.coprime
end
end SigmaAlphabetRuns

/-! All prime divisors of the sum of proper divisors must divide the letter minus one. -/

namespace SigmaAlphabetRuns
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
open SigmaAlphabetCosts

def Difference (n : ℕ) := ∀ p : ℕ,p.Prime → p ∣ σ 1 n-n → p ∣ n-1

lemma difference (h : Admits (fun _ => n)) (g : 1 < n) (b : Loop n) :
    Difference n := by
  intro p v r
  have t : Bounded (fun _ => n) n := fun _ => ⟨Nat.zero_lt_of_lt g,le_rfl⟩
  have w : Clean (fun _ => n) := fun _ _ => b.coprime
  have u : Repeat (fun _ => n) 0 1 (p-1) := fun _ _ _ _ => rfl
  have z := h.power_test t w (fun _ => g) (by decide : 0 < 1) v u
    (by simpa [topCoeff,bottom] using r)
  have a : p ∣ n*(σ 1 n-1) := by simpa [bias,bottom,price] using z
  have l := sigma_ge g
  have e : n ≡ σ 1 n [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr r
  have f : ¬p ∣ n := fun d => (b p v d).1 ((e.dvd_iff dvd_rfl).mp d)
  have k : 1 ≡ σ 1 n [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr
    ((v.dvd_mul.mp a).resolve_left f)
  exact (Nat.modEq_iff_dvd' g.le).mp (k.trans e.symm)

structure Long (c : ℕ → ℕ) (p : ℕ) : Prop where
  runs : ∀ K,∃ i,Flat c p i (K+1)
  gt : 1 < p
  loop : Loop p
  diff : Difference p

theorem long (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (d : B^4 < x a)
    (g : Nonintegral (chunks x a)) (u : Mild (chunks x a))
    (s : Shape (chunks x a) p q w) : Long (chunks x a) p := by
  have r := s.runs (rules o h d) g u
  have f := Shape_loop o h d g u s
  obtain ⟨i,y⟩ := appears s.frequent
  have l : 1 < p := y ▸ (SigmaPlover.tail o h d i).1
  exact ⟨r,l,f,difference (patches o h d r) l f⟩

#print axioms Difference
#print axioms difference
#print axioms Long
#print axioms long
end
end SigmaAlphabetRuns

/-! If three nonintegral letters suffice, two admit constant runs of every length and supply all of each other's primes. -/

namespace SigmaAlphabetRuns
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
open SigmaAlphabetCosts

def Transfer (a b : ℕ) :=
  ∀ p : ℕ,p.Prime → p ∣ a → p ∣ σ 1 b ∧ ¬p ∣ b

def Extreme (c : ℕ → ℕ) :=
  ∃ a b z,Shape c a b z ∧ Appears c z ∧ Long c a ∧ Long c b ∧
    Transfer a b ∧ Transfer b a

theorem extreme (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (d : B^4 < x a)
    (u : Mild (chunks x a)) (v : S.card ≤ 3) (m : ∀ j,chunks x a j ∈ S)
    (g : Nonintegral (chunks x a)) : Extreme (chunks x a) := by
  have t := rules o h d
  obtain ⟨p,q,z,s,w⟩ := shape t v m g (any_start o h) u
  exact ⟨p,q,z,s,w,long o h d g u s,long o h d g u s.symm,
    fun _ => s.support t g u,fun _ => s.symm.support t g u⟩

theorem four (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (d : B^4 < x a)
    (u : Mild (chunks x a)) (m : ∀ j,chunks x a j ∈ S)
    (g : ∀ j,IsPrimePow (chunks x a j)) : 4 ≤ S.card := by
  by_contra! r
  obtain ⟨p,q,z,s,_,l,_⟩ := extreme o h d u (show S.card ≤ 3 by omega) m
    (fun j => power_nonintegral (g j))
  obtain ⟨i,f⟩ := appears s.frequent
  exact l.loop.no_power (f ▸ g i)

theorem no_two_powers (o : Orbit x) (h : ∀ i,repeats x a i ≤ B)
    (d : B^4 < x a) (u : ∀ j,chunks x a j=p ∨ chunks x a j=q)
    (g : ∀ j,IsPrimePow (chunks x a j)) : False := by
  obtain ⟨i,e⟩ := binary (separate_tail o h) u
  exact (loop o h d e).no_power (g i)

#print axioms Transfer
#print axioms Extreme
#print axioms extreme
#print axioms four
#print axioms no_two_powers
end
end SigmaAlphabetRuns
