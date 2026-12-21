import SigmaPuffinPaper

/-! Three cofactor letters force a letter with no external prime supply. -/

/-! Small prime divisibility is visible in the labels. A prime from a divisor sum cannot divide the next label. -/

namespace SigmaAlphabetRules
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {S : Finset ℕ} {u' v' w y : ℕ}

def Sends (a b : ℕ) := ∃ p,p.Prime ∧ p ∣ σ 1 a ∧ p ∣ b

structure Rules (x c : ℕ → ℕ) (B : ℕ) : Prop where
  path : Walk c x
  bound : ∀ i,c i ≤ B
  small : ∀ i p,p.Prime → p ≤ B → (p ∣ x i ↔ p ∣ c i)
  next : ∀ i,σ 1 (c i) ∣ x (i+1)+1
  sep : Separate c

lemma rules (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (v : B^4 < x a) :
    Rules (fun i => x (a+i)) (chunks x a) (B^2) := by
  refine ⟨walk_tail o h v,fun i => (SigmaPlover.tail o h v i).2.1,?_,?_,separate_tail o h⟩
  · intro i p t m
    obtain ⟨q,g,l,_,e⟩ := (SigmaPlover.tail o h v i).2.2.2.1
    rw [e,t.dvd_mul]
    have r : ¬p ∣ q := by
      intro z
      have := ((Nat.dvd_prime g).mp z).resolve_left t.ne_one
      omega
    simp only [r,or_false]
  intro i
  obtain ⟨q,g,_,t,e⟩ := (SigmaPlover.tail o h v i).2.2.2.1
  rw [←Nat.add_assoc,SigmaOuzel.succ o,evaluate g t e]
  exact dvd_mul_right _ _

lemma Rules.avoid (u : Rules x c B) (i : ℕ) : ¬Sends (c i) (c (i+1)) := by
  rintro ⟨p,g,h,m⟩
  have b := (Nat.le_of_dvd (u.path.pos _) m).trans (u.bound _)
  have t := (u.small _ _ g b).mpr m
  exact g.not_dvd_one ((Nat.dvd_add_right t).mp (h.trans (u.next i)))

#print axioms Sends
#print axioms Rules
#print axioms rules
#print axioms Rules.avoid
end
end SigmaAlphabetRules

/-! Each letter that occurs has an exit to a different letter. -/

namespace SigmaAlphabetRules
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {S : Finset ℕ} {u' v' w y : ℕ}

def Appears (c : ℕ → ℕ) (a : ℕ) := ∃ i,c i=a

def Closed (c : ℕ → ℕ) :=
  ∀ i,∃ j,c j ≠ c i ∧ Sends (c j) (c i)

lemma leave (s : Separate c) (i : ℕ) :
    ∃ j,i ≤ j ∧ c j=c i ∧ c (j+1) ≠ c i := by
  by_contra! h
  have e (n : ℕ) : c (i+n)=c i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [←add_assoc]
      exact h _ (by omega) ih
  apply s i (i+1) (by omega)
  intro l n _
  rw [e,add_assoc,e]

lemma three (v : S.card ≤ 3) (m : ∀ i,c i ∈ S)
    (e : c i ≠ c j) (g : c i ≠ c k) (z : c j ≠ c k) (n : ℕ) :
    c n=c i ∨ c n=c j ∨ c n=c k := by
  by_contra! h
  have t : ({c n,c i,c j,c k} : Finset ℕ) ⊆ S := by
    intro b u
    simp only [mem_insert,mem_singleton] at u
    rcases u with rfl|rfl|rfl|rfl <;> exact m _
  have a := (Finset.card_le_card t).trans v
  simp [h.1,h.2.1,h.2.2,e,g,z] at a

lemma Rules.no_edge (u : Rules x c B) (v : Sends a b) (e : c i=a) :
    c (i+1) ≠ b := by
  intro r
  exact u.avoid i (by rwa [e,r])

#print axioms Appears
#print axioms Closed
#print axioms leave
#print axioms three
#print axioms Rules.no_edge
end
end SigmaAlphabetRules

/-! If every letter has an external source, three letters force a directed cycle of changes. -/

namespace SigmaAlphabetRules
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {S : Finset ℕ} {u' v' w y : ℕ}

lemma Rules.triangle (u : Rules x c B) (d : Closed c) (v : S.card ≤ 3)
    (m : ∀ j,c j ∈ S) (e : c i ≠ c (i+1)) :
    ∃ k,Sends (c i) (c k) ∧ ∀ j,c j=c (i+1) →
      c (j+1)=c (i+1) ∨ c (j+1)=c k := by
  obtain ⟨k,g,t⟩ := d (i+1)
  have a : c i ≠ c k := fun h => u.no_edge t h rfl
  have y := three v m e a g.symm
  obtain ⟨l,_,l₁,l₂⟩ := leave u.sep k
  have l₃ := ((y (l+1)).resolve_right
    (fun h => l₂ (h.resolve_left (u.no_edge t l₁))))
  have b : Sends (c (i+1)) (c i) := by
    obtain ⟨j,h,w⟩ := d i
    rcases (y j).resolve_left h with z|z
    · rwa [z] at w
    rw [z] at w
    exact (u.no_edge w l₁ l₃).elim
  have f (j) (h : c j=c (i+1)) := (y (j+1)).resolve_left (u.no_edge b h)
  refine ⟨k,?_,f⟩
  obtain ⟨j,h,w⟩ := d k
  rcases y j with z|z|z
  · rwa [z] at w
  · rw [z] at w
    obtain ⟨s,_,a',b'⟩ := leave u.sep (i+1)
    exact (u.no_edge w a' ((f s a').resolve_left b')).elim
  exact (h z).elim

#print axioms Rules.triangle
end
end SigmaAlphabetRules

/-! At each change a prime of the previous divisor sum resets the residue used to detect the next change. -/

namespace SigmaAlphabetRules
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {S : Finset ℕ} {u' v' w y : ℕ}

def Sync (x c : ℕ → ℕ) (B i j : ℕ) :=
  c i=c j ∧ ∃ p a,p.Prime ∧ p ≤ B ∧ ¬p ∣ c i ∧ p ∣ a ∧
    (∀ n,c n=c i → c (n+1)=c i ∨ c (n+1)=a) ∧ x i ≡ x j [MOD p]

lemma Rules.reset (u : Rules x c B) (d : Closed c) (v : S.card ≤ 3)
    (m : ∀ j,c j ∈ S) (e : c i ≠ c (i+1)) (g : c i=c j) (h : c (i+1)=c (j+1)) :
    Sync x c B (i+1) (j+1) := by
  obtain ⟨k,⟨p,t,r,b⟩,w⟩ := u.triangle d v m e
  have l := (Nat.le_of_dvd (u.path.pos _) b).trans (u.bound _)
  refine ⟨h,p,c k,t,l,fun a => u.avoid i ⟨p,t,r,a⟩,b,w,?_⟩
  have y : p ∣ σ 1 (c j) := g ▸ r
  exact Nat.ModEq.add_right_cancel' 1
    ((Nat.modEq_zero_iff_dvd.mpr (r.trans (u.next i))).trans
      (Nat.modEq_zero_iff_dvd.mpr (y.trans (u.next j))).symm)

lemma Rules.carry (u : Rules x c B) (g : p.Prime) (h : ¬p ∣ c i) (e : c i=c j)
    (r : x i ≡ x j [MOD p]) : x (i+1) ≡ x (j+1) [MOD p] := by
  apply Nat.ModEq.cancel_left_of_coprime (g.coprime_iff_not_dvd.mpr h)
  rw [u.path.step i]
  have a := u.path.step j
  rw [←e] at a
  rw [a]
  exact (r.mul_left _).add_right _

#print axioms Sync
#print axioms Rules.reset
#print axioms Rules.carry
end
end SigmaAlphabetRules

/-! Matching states force matching changes and propagate synchronization indefinitely. -/

namespace SigmaAlphabetRules
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {S : Finset ℕ} {u' v' w y : ℕ}

lemma Rules.advance (u : Rules x c B) (d : Closed c) (v : S.card ≤ 3)
    (m : ∀ j,c j ∈ S) (r : Sync x c B i j) : Sync x c B (i+1) (j+1) := by
  obtain ⟨e,p,a,t,l,z,b,w,g⟩ := r
  have h := u.carry t z e g
  have f : p ∣ c (i+1) ↔ p ∣ c (j+1) :=
    (u.small _ _ t l).symm.trans ((h.dvd_iff dvd_rfl).trans (u.small _ _ t l))
  have e' : c (i+1)=c (j+1) := by
    rcases w i rfl with s|s <;> rcases w j e.symm with q|q
    · exact s.trans q.symm
    · rw [s,q] at f
      exact (z (f.mpr b)).elim
    · rw [s,q] at f
      exact (z (f.mp b)).elim
    exact s.trans q.symm
  by_cases k : c i=c (i+1)
  · exact ⟨e',p,a,t,l,by rwa [←k],b,by rw [←k];exact w,h⟩
  exact u.reset d v m k e e'

lemma Rules.unique (u : Rules x c B) (d : Closed c) (v : S.card ≤ 3)
    (m : ∀ j,c j ∈ S) (r : Sync x c B i j) : i=j := by
  have h (n) : Sync x c B (i+n) (j+n) := by
    induction n with
    | zero => exact r
    | succ n ih => exact u.advance d v m ih
  rcases lt_trichotomy i j with e|e|e
  · exact (u.sep _ _ e (fun _ t _ => (h t).1)).elim
  · exact e
  exact (u.sep _ _ e (fun _ t _ => (h t).1.symm)).elim

#print axioms Rules.advance
#print axioms Rules.unique
end
end SigmaAlphabetRules

/-! An alphabet of at most three letters must have a letter receiving no prime from any other divisor sum. -/

namespace SigmaAlphabetRules
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {S : Finset ℕ} {u' v' w y : ℕ}

theorem Rules.impossible (u : Rules x c B) (d : Closed c) (v : S.card ≤ 3)
    (m : ∀ j,c j ∈ S) : False := by
  let A := {i | c i ≠ c (i+1)}
  let F := fun i => (c i,c (i+1))
  have r : Set.MapsTo F A ((S : Set ℕ) ×ˢ (S : Set ℕ)) := fun i _ => ⟨m _,m _⟩
  have t : Set.InjOn F A := by
    intro i h j _ e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact Nat.succ.inj (u.unique d v m (u.reset d v m h a b))
  obtain ⟨a,g⟩ := (Set.Finite.of_injOn r t (S.finite_toSet.prod S.finite_toSet)).bddAbove
  obtain ⟨j,l,h,w⟩ := leave u.sep (a+1)
  have f : j ∈ A := fun e => w (e.symm.trans h)
  exact (show j ≤ a from g f).not_gt l

theorem Rules.source (u : Rules x c B) (v : S.card ≤ 3) (m : ∀ j,c j ∈ S) :
    ∃ i,∀ j,c j ≠ c i → ¬Sends (c j) (c i) := by
  by_contra! h
  exact u.impossible h v m

theorem source (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (d : B^4 < x a)
    (v : S.card ≤ 3) (m : ∀ j,chunks x a j ∈ S) :
    ∃ i,∀ j,chunks x a j ≠ chunks x a i →
      ¬Sends (chunks x a j) (chunks x a i) :=
  (rules o h d).source v m

#print axioms Rules.impossible
#print axioms Rules.source
#print axioms source
end
end SigmaAlphabetRules
