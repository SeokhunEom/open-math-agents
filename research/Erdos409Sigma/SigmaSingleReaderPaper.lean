import SigmaAlphabetRunsPaper

/-! Decoding a cofactor word with a finite state and one prime forces linear growth of the denominator exponent. -/

/-! A finite state and one prime power read the word until its reduced denominator first uses that prime. -/

namespace SigmaSingleReader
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
variable {α : Type} {state : ℕ → α}

def ReadsAt (x c : ℕ → ℕ) (p k : ℕ) (state : ℕ → α) :=
  ∀ i j,state i=state j → x i ≡ x j [MOD p^k] → c i=c j ∧ state (i+1)=state (j+1)

lemma transport (w : Walk c x) (g : p.Prime) (h : Match c i j d)
    (v : height c p i d ≤ 0) (e : x i ≡ x j [MOD p^k]) :
    x (i+d) ≡ x (j+d) [MOD p^k] := by
  have u : ¬p ∣ den c i d := by
    rw [g.dvd_iff_one_le_factorization (den_pos w i d).ne',valuation w]
    omega
  apply Nat.ModEq.cancel_left_of_coprime ((g.coprime_iff_not_dvd.mpr u).pow_left k)
  apply (e.symm.mul_left (num c i d)).add_left_cancel
  rw [w.diff h]

lemma ReadsAt.matching (r : ReadsAt x c p k state) (w : Walk c x) (g : p.Prime)
    (t : state i=state j) (e : x i ≡ x j [MOD p^k])
    (v : ∀ d,d < l → height c p i d ≤ 0) :
    Match c i j l ∧ state (i+l)=state (j+l) := by
  induction l with
  | zero => exact ⟨fun _ h => by omega,t⟩
  | succ l ih =>
    obtain ⟨u,z⟩ := ih (fun d h => v d (by omega))
    obtain ⟨a,b⟩ := r _ _ z (transport w g u (v _ (by omega)) e)
    refine ⟨?_,by rw [←Nat.add_assoc,←Nat.add_assoc];exact b⟩
    intro d h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with s|rfl
    · exact u d s
    exact a

#print axioms ReadsAt
#print axioms transport
#print axioms ReadsAt.matching
end
end SigmaSingleReader

/-! After the first occurrence of a state and residue, the first denominator hit is uniformly bounded. -/

namespace SigmaSingleReader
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
variable {α : Type} {state : ℕ → α}

lemma ReadsAt.deadline (r : ReadsAt x c p k state) (w : Walk c x) (g : p.Prime)
    (s : Separate c) (i : ℕ) :
    ∃ d,∀ j,i < j → state i=state j → x i ≡ x j [MOD p^k] → 0 < height c p j d := by
  by_cases h : ∃ d,0 < height c p i d
  · let d := Nat.find h
    have v : 0 < height c p i d := Nat.find_spec h
    have b (l) (u : l < d) : height c p i l ≤ 0 := le_of_not_gt (Nat.find_min h u)
    refine ⟨d,fun j _ t e => ?_⟩
    obtain ⟨a,y,_⟩ := (r.matching w g t e b).1.parameters
    unfold height at v ⊢
    rwa [a,y] at v
  push Not at h
  refine ⟨0,fun j b t e => ?_⟩
  exact (s i j b fun l => (r.matching w g t e (fun d _ => h d)).1).elim

theorem ReadsAt.uniform [Finite α] (r : ReadsAt x c p k state) (w : Walk c x)
    (g : p.Prime) (s : Separate c) :
    ∃ L,∀ i,L < i → ∃ d,d ≤ L ∧ 0 < height c p i d := by
  let := Fintype.ofFinite α
  let tag (i : ℕ) : α × Fin (p^k) :=
    (state i,⟨x i % p^k,Nat.mod_lt _ (pow_pos g.pos _)⟩)
  have pick (t : α × Fin (p^k)) :
      ∃ b,∀ j,b < j → tag j=t → ∃ d,d ≤ b ∧ 0 < height c p j d := by
    by_cases h : ∃ i,tag i=t
    · obtain ⟨i,rfl⟩ := h
      obtain ⟨d,y⟩ := r.deadline w g s i
      refine ⟨i+d,fun j m e => ⟨d,by omega,y j (by omega) ?_ ?_⟩⟩
      · exact congrArg Prod.fst e.symm
      exact congrArg (fun v => v.2.val) e.symm
    exact ⟨0,fun j _ e => (h ⟨j,e⟩).elim⟩
  choose f q using pick
  refine ⟨univ.sup f,fun i m => ?_⟩
  have u := Finset.le_sup (f:=f) (mem_univ (tag i))
  obtain ⟨d,v,e⟩ := q _ i (lt_of_le_of_lt u m) rfl
  exact ⟨d,v.trans u,e⟩

#print axioms ReadsAt.deadline
#print axioms ReadsAt.uniform
end
end SigmaSingleReader

/-! Decoding with one prime and a finite state forces positive linear growth in that denominator exponent. -/

namespace SigmaSingleReader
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
variable {α : Type} {state : ℕ → α}

theorem ReadsAt.growth [Finite α] (r : ReadsAt x c p k state) (t : Rules x c B)
    (g : p.Prime) : Fast c p := by
  obtain ⟨L,h⟩ := r.uniform t.path g t.sep
  let A := L+1
  have z (i : ℕ) : ∃ d,0 < d ∧ d ≤ L ∧ 0 < height c p (A+i) d := by
    obtain ⟨d,m,u⟩ := h (A+i) (by unfold A;omega)
    refine ⟨d,?_,m,u⟩
    by_contra! b
    rw [show d=0 by omega] at u
    simp [height,bottom,topCoeff] at u
  choose d a b y using z
  let F : ℕ → ℕ := Nat.rec 0 (fun _ j => j+d j)
  have s (n) : A+F (n+1)=A+F n+d (F n) := (Nat.add_assoc _ _ _).symm
  have e : Steps c {p} 0 L (fun n => A+F n) (fun _ => p) := by
    refine ⟨fun _ => mem_singleton_self _,?_,?_,?_⟩
    · apply strictMono_nat_of_lt_succ
      intro n
      simp only [s]
      exact Nat.lt_add_of_pos_right (a _)
    · intro n
      simp only [s]
      exact Nat.add_le_add_left (b _) _
    intro n
    simp only [s,Nat.add_sub_cancel_left,Nat.cast_zero]
    exact y _
  apply e.linear t.path t.bound (T:=0)
  intro m _
  simp [count]

theorem ReadsAt.impossible [Finite α] (r : ReadsAt x c p k state)
    (t : Rules x c B) (u : Mild c) (g : p.Prime) : False :=
  u.excludes t.path g (r.growth t g)

#print axioms ReadsAt.growth
#print axioms ReadsAt.impossible
end
end SigmaSingleReader

/-! Two distinct positive letters can be distinguished by a single prime-power divisibility test. -/

namespace SigmaSingleReader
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
variable {α : Type} {state : ℕ → α}

lemma distinguish (v : 0 < a) (u : 0 < b) (e : ¬a ∣ b) :
    ∃ p k : ℕ,p.Prime ∧ p^k ∣ a ∧ ¬p^k ∣ b := by
  rw [←Nat.factorization_le_iff_dvd v.ne' u.ne'] at e
  have r : ∃ p : ℕ,b.factorization p < a.factorization p := by
    by_contra! t
    exact e t
  obtain ⟨p,z⟩ := r
  have g : p.Prime := by
    by_contra l
    rw [Nat.factorization_eq_zero_of_not_prime a l] at z
    omega
  exact ⟨p,a.factorization p,g,(g.pow_dvd_iff_le_factorization v.ne').mpr le_rfl,
    fun h => z.not_ge ((g.pow_dvd_iff_le_factorization u.ne').mp h)⟩

lemma test (v : 0 < a) (u : 0 < b) (e : a ≠ b) :
    ∃ p k : ℕ,p.Prime ∧ ¬(p^k ∣ a ↔ p^k ∣ b) := by
  by_cases y : a ∣ b
  · obtain ⟨p,k,g,z,h⟩ := distinguish u v (fun d => e (Nat.dvd_antisymm y d))
    exact ⟨p,k,g,fun f => h (f.mpr z)⟩
  obtain ⟨p,k,g,z,h⟩ := distinguish v u y
  exact ⟨p,k,g,fun f => h (f.mp z)⟩

def Extracts (x c : ℕ → ℕ) (M : ℕ) := ∀ i,(x i).gcd M=c i

lemma Extracts.read (u : Extracts x c M) (e : x i ≡ x j [MOD d]) :
    d ∣ c i ↔ d ∣ c j := by
  rw [←u i,←u j,Nat.dvd_gcd_iff,Nat.dvd_gcd_iff,e.dvd_iff dvd_rfl]

#print axioms distinguish
#print axioms test
#print axioms Extracts
#print axioms Extracts.read
end
end SigmaSingleReader

/-! When a finite state detects one of three letters, a single prime power suffices for the other two. -/

namespace SigmaSingleReader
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
variable {α : Type} {state : ℕ → α}

structure Marks (c : ℕ → ℕ) (b : ℕ) (state : ℕ → α) : Prop where
  detects : ∀ i j,state i=state j → (c i=b ↔ c j=b)
  advances : ∀ i j,state i=state j → c i=c j → state (i+1)=state (j+1)

lemma Marks.reads (m : Marks c b state) (e : Extracts x c M)
    (v : ∀ i,c i=a ∨ c i=w ∨ c i=b) (d : ¬(p^k ∣ a ↔ p^k ∣ w)) :
    ReadsAt x c p k state := by
  intro i j g r
  have z : c i=c j := by
    have h := m.detects i j g
    by_cases l : c i=b
    · exact l.trans (h.mp l).symm
    have y := e.read r
    have vi : c i=a ∨ c i=w := (v i).imp_right (fun s => s.resolve_right l)
    have vj : c j=a ∨ c j=w := (v j).imp_right (fun s => s.resolve_right (mt h.mpr l))
    rcases vi with f|f <;> rcases vj with q|q
    · exact f.trans q.symm
    · rw [f,q] at y
      exact (d y).elim
    · rw [f,q] at y
      exact (d y.symm).elim
    exact f.trans q.symm
  exact ⟨z,m.advances _ _ g z⟩

theorem Marks.impossible [Finite α] (m : Marks c b state) (t : Rules x c B)
    (u : Mild c) (e : Extracts x c M) (v : ∀ i,c i=a ∨ c i=w ∨ c i=b)
    (l : 0 < a) (r : 0 < w) (z : a ≠ w) : False := by
  obtain ⟨p,k,g,d⟩ := test l r z
  exact (m.reads e v d).impossible t u g

#print axioms Marks
#print axioms Marks.reads
#print axioms Marks.impossible
end
end SigmaSingleReader

/-! A prime present only on one letter, and dividing its divisor sum, tracks that letter in a finite state. -/

namespace SigmaSingleReader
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
variable {α : Type} {state : ℕ → α}

def residue (x : ℕ → ℕ) (g : p.Prime) (i : ℕ) : Fin p :=
  ⟨x i % p,Nat.mod_lt _ g.pos⟩

lemma restart (t : Rules x c B) (e : c i=c j) (g : p ∣ σ 1 (c i)) :
    x (i+1) ≡ x (j+1) [MOD p] := by
  have h : p ∣ σ 1 (c j) := e ▸ g
  exact Nat.ModEq.add_right_cancel' 1
    ((Nat.modEq_zero_iff_dvd.mpr (g.trans (t.next i))).trans
      (Nat.modEq_zero_iff_dvd.mpr (h.trans (t.next j))).symm)

lemma marks_of_reset (t : Rules x c B) (u : Extracts x c M)
    (g : p.Prime) (h : p ∣ σ 1 b) (v : ∀ i,p ∣ c i ↔ c i=b) :
    Marks c b (residue x g) := by
  constructor
  · intro i j e
    have y : x i ≡ x j [MOD p] := congrArg Fin.val e
    rw [←v,←v,u.read y]
  intro i j e y
  apply Fin.ext
  by_cases l : p ∣ c i
  · exact restart t y (by rw [(v i).mp l];exact h)
  exact t.carry g l y (congrArg Fin.val e)

#print axioms residue
#print axioms restart
#print axioms marks_of_reset
end
end SigmaSingleReader

/-! A prime shared with a second letter still determines the complementary letter if that second letter cannot precede it. -/

namespace SigmaSingleReader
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
variable {α : Type} {state : ℕ → α}

def skip (c : ℕ → ℕ) (a i : ℕ) := ∃ j,i=j+1 ∧ c j=a

def stored (x c : ℕ → ℕ) (a : ℕ) (g : p.Prime) (i : ℕ) :=
  if skip c a i then none else some (residue x g i)

lemma stored_succ (g : p.Prime) (x c : ℕ → ℕ) (a i : ℕ) :
    stored x c a g (i+1)=if c i=a then none else some (residue x g (i+1)) := by
  simp [stored,skip]

lemma spare (g : p.Prime) (s : ∀ i,c i=a → c (i+1) ≠ b)
    (e : stored x c a g i=stored x c a g j) (l : c i=b) :
    x i ≡ x j [MOD p] := by
  have u : ¬skip c a i := by
    rintro ⟨z,rfl,h⟩
    exact s _ h l
  simp only [stored,u,↓reduceIte] at e
  split at e
  · contradiction
  exact congrArg Fin.val (Option.some.inj e)

lemma marks_of_omit (t : Rules x c B) (u : Extracts x c M)
    (g : p.Prime) (h : p ∣ σ 1 w) (v : ∀ i,c i=a ∨ c i=w ∨ c i=b)
    (r : ∀ i,¬p ∣ c i ↔ c i=b) (s : ∀ i,c i=a → c (i+1) ≠ b) :
    Marks c b (stored x c a g) := by
  constructor
  · intro i j e
    constructor
    · intro l
      exact (r j).mp (mt (u.read (spare g s e l)).mpr ((r i).mpr l))
    intro l
    exact (r i).mp (mt (u.read (spare g s e.symm l)).mpr ((r j).mpr l))
  intro i j e y
  rw [stored_succ,stored_succ,←y]
  split
  · rfl
  next z =>
    apply congrArg some
    apply Fin.ext
    rcases (v i).resolve_left z with f|f
    · exact restart t y (by rw [f];exact h)
    exact t.carry g ((r i).mpr f) y (spare g s e f)

#print axioms skip
#print axioms stored
#print axioms stored_succ
#print axioms spare
#print axioms marks_of_omit
end
end SigmaSingleReader
