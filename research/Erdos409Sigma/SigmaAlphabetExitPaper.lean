import SigmaAlphabetRunsPaper

/-! A new prime cannot follow a sufficiently long repetition. This excludes the nonintegral three-letter case. -/

/-! First occurrence of a residue in a deterministic trajectory modulo p. -/

namespace SigmaAlphabetExit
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
open SigmaAlphabetCosts SigmaAlphabetRuns

lemma first (v : 0 < p) (f : ℕ → ℕ)
    (h : ∀ k l,k < p → l < p → f k ≡ f l [MOD p] → f (k+1) ≡ f (l+1) [MOD p]) :
    ∃ j,j < p ∧ f j ≡ f p [MOD p] := by
  let tag (i : Fin (p+1)) : Fin p := ⟨f i % p,Nat.mod_lt _ v⟩
  obtain ⟨u,w,z,e⟩ := Fintype.exists_ne_map_eq_of_card_lt tag (by simp)
  have r : ∃ k l : ℕ,k < l ∧ l ≤ p ∧ f k ≡ f l [MOD p] := by
    have ne : u.val ≠ w.val := fun b => z (Fin.ext b)
    have m : f u ≡ f w [MOD p] := congrArg Fin.val e
    rcases lt_or_gt_of_ne ne with b|b
    · exact ⟨u,w,b,by omega,m⟩
    exact ⟨w,u,b,by omega,m.symm⟩
  obtain ⟨k,l,b,y,g⟩ := r
  have a (d : ℕ) (q : l+d ≤ p) : f (k+d) ≡ f (l+d) [MOD p] := by
    induction d with
    | zero => exact g
    | succ d ih =>
      rw [←add_assoc,←add_assoc]
      exact h _ _ (by omega) (by omega) (ih (by omega))
  refine ⟨k+(p-l),by omega,?_⟩
  simpa only [Nat.add_sub_cancel' y] using a (p-l) (by omega)

lemma across (t : Rules x c B) (v : p.Prime) (e : Match c i j d)
    (h : ∀ k,k < d → ¬p ∣ c (j+k)) (r : x i ≡ x j [MOD p]) :
    x (i+d) ≡ x (j+d) [MOD p] := by
  induction d with
  | zero => exact r
  | succ d ih =>
    have g := e d (by omega)
    rw [←add_assoc,←add_assoc]
    exact t.carry v (by rw [g];exact h d (by omega)) g
      (ih (fun k b => e k (by omega)) (fun k b => h k (by omega)))

#print axioms first
#print axioms across
end
end SigmaAlphabetExit

/-! A block repeated p times cannot be followed by a new prime p. -/

namespace SigmaAlphabetExit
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
open SigmaAlphabetCosts SigmaAlphabetRuns

theorem block_exit (t : Rules x c B) (v : p.Prime) (z : 0 < d)
    (r : Repeat c i d (p-1)) (g : p ∣ c (i+p*d)) :
    ∃ j,j < d ∧ p ∣ c (i+j) := by
  by_contra! h
  have q := (Nat.le_of_dvd (t.path.pos _) g).trans (t.bound _)
  have u : ∀ k,k < p → Match c (i+k*d) i d :=
    fun k e => r _ (by omega)
  have step (k l : ℕ) (b : k < p) (a : l < p)
      (y : x (i+k*d) ≡ x (i+l*d) [MOD p]) :
      x (i+(k+1)*d) ≡ x (i+(l+1)*d) [MOD p] := by
    simp only [Nat.succ_mul,←Nat.add_assoc]
    refine across t v (fun j e => (u _ b j e).trans (u _ a j e).symm) ?_ y
    intro j e
    rw [u _ a j e]
    exact h j e
  obtain ⟨j,b,e⟩ := first v.pos (fun k => x (i+k*d)) step
  have m := (t.small _ p v q).mp ((e.dvd_iff dvd_rfl).mpr ((t.small _ _ v q).mpr g))
  exact h 0 z (by rw [←u _ b 0 z,Nat.add_zero];exact m)

#print axioms block_exit
end
end SigmaAlphabetExit

/-! Past a long constant stretch, every prime in the next letter must have been present throughout the stretch. -/

namespace SigmaAlphabetExit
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
open SigmaAlphabetCosts SigmaAlphabetRuns

def Inside (b a : ℕ) := ∀ p : ℕ,p.Prime → p ∣ b → p ∣ a

lemma flat_exit (t : Rules x c B) (f : Flat c a i k) (b : B ≤ k) :
    Inside (c (i+k)) a := by
  intro p v g
  have y := (Nat.le_of_dvd (t.path.pos _) g).trans ((t.bound _).trans b)
  let j := i+(k-p)
  have r : Repeat c j 1 (p-1) := by
    intro u m z l
    have := v.pos
    simp only [j,Nat.mul_one,add_assoc]
    rw [f _ (by omega),f _ (by omega)]
  have e : j+p*1=i+k := by unfold j;omega
  obtain ⟨z,l,h⟩ := block_exit t v (by decide : 0 < 1) r (by rw [e];exact g)
  have := v.pos
  unfold j at h
  rwa [Nat.add_assoc,f _ (by omega)] at h

theorem exit (t : Rules x c B) (f : Flat c a i (B+1)) :
    ∃ j,c j=a ∧ c (j+1) ≠ a ∧ Inside (c (j+1)) a := by
  by_contra! h
  have k (n : ℕ) : Flat c a i n := by
    induction n with
    | zero => exact fun z m => by omega
    | succ n ih =>
      intro z m
      by_cases e : z < n
      · exact ih z e
      have := show z=n by omega
      subst z
      by_cases l : n < B+1
      · exact f n l
      obtain _|n := n
      · omega
      rw [←Nat.add_assoc]
      by_contra g
      exact h _ (ih n (by omega)) g (by rw [Nat.add_assoc];exact flat_exit t ih (by omega))
  apply t.sep i (i+1) (by omega)
  intro n z e
  rw [k n z e,add_assoc,k (n+1) (1+z) (by omega)]

#print axioms Inside
#print axioms flat_exit
#print axioms exit
end
end SigmaAlphabetExit

/-! The same third letter cannot support exits from arbitrarily long stretches of both coprime letters. -/

namespace SigmaAlphabetExit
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
open SigmaAlphabetCosts SigmaAlphabetRuns

lemma third_inside (t : Rules x c B) (s : Shape c a b w) (u : Long c a) :
    Inside w a := by
  obtain ⟨i,f⟩ := u.runs B
  obtain ⟨j,y,z,q⟩ := exit t f
  rcases s.cover (j+1) with h|h|h
  · exact (z h).elim
  · have v := t.avoid j
    rw [y,h] at v
    exact (v s.left).elim
  rwa [h] at q

theorem no_three (t : Rules x c B) (g : ∀ i,1 < c i) (h : Extreme c) : False := by
  obtain ⟨a,b,z,s,⟨j,e⟩,u,v,l,_⟩ := h
  have k : 1 < z := e ▸ g j
  obtain ⟨p,m,d⟩ := Nat.exists_prime_and_dvd k.ne'
  exact (l p m (third_inside t s u p m d)).2 (third_inside t s.symm v p m d)

theorem four (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (d : B^4 < x a)
    (u : Mild (chunks x a)) (m : ∀ j,chunks x a j ∈ S)
    (g : Nonintegral (chunks x a)) : 4 ≤ S.card := by
  by_contra! l
  exact no_three (rules o h d) (fun i => (SigmaPlover.tail o h d i).1)
    (extreme o h d u (by omega) m g)

#print axioms third_inside
#print axioms no_three
#print axioms four
end
end SigmaAlphabetExit
