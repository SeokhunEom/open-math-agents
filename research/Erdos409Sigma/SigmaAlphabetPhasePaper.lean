import SigmaSingleReaderPaper
import SigmaAlphabetExitPaper

/-! At least four letters must occur whenever the prefix denominators satisfy the smallness hypothesis. -/

/-! Count exits and control a nonintegral letter with no external supplier. -/

namespace SigmaAlphabetPhase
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
open SigmaSingleReader

structure Trio (c : ℕ → ℕ) (a w b : ℕ) : Prop where
  cover : ∀ i,c i=a ∨ c i=w ∨ c i=b
  aw : a ≠ w
  ab : a ≠ b
  wb : w ≠ b
  high : 1 < a
  mid : 1 < w
  low : 1 < b

lemma Trio.total (s : Trio c a w b) (n : ℕ) :
    n=count c n a+count c n w+count c n b := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count_step,count_step c w,count_step c b]
    rcases s.cover n with e|e|e <;>
      simp only [e,s.aw,s.aw.symm,s.ab,s.ab.symm,s.wb,s.wb.symm, ↓reduceIte] <;> omega

lemma exits (e : ∀ i,c i=w → c (i+1)=b) (n : ℕ) :
    count c n w ≤ count c n b+1 := by
  suffices h : count c n w ≤ count c (n+1) b by
    rw [count_step] at h
    split at h <;> omega
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count_step,count_step c b (n+1)]
    by_cases u : c n=w
    · simp only [u,e _ u, ↓reduceIte]
      omega
    simp only [u, ↓reduceIte]
    omega

lemma alone (t : Rules x c B) (z : 1 < b)
    (h : ∀ i,c i ≠ b → ¬Sends (c i) b) (f : ¬b ∣ σ 1 b)
    (v : den c 0 n ≤ 2^m) : count c n b ≤ m := by
  obtain ⟨p,g,r⟩ := SigmaAlphabetCosts.positive (by omega : 0 < b) f
  have u (i) (l : fee p (c i) < 0) : c i ∈ (∅ : Finset ℕ) := by
    by_cases e : c i=b
    · rw [e] at l;omega
    exact (h i e ⟨p,g,by
      by_contra d
      unfold fee at l
      rw [Nat.factorization_eq_zero_of_not_dvd d] at l
      omega,cost_prime r⟩).elim
  have y := debit t r u n
  have k := ceiling t.path g v
  simp [tally] at y
  omega

#print axioms Trio
#print axioms Trio.total
#print axioms exits
#print axioms alone
end
end SigmaAlphabetPhase

/-! If w leads only to b and a also leads to b, then b must divide its divisor sum. -/

namespace SigmaAlphabetPhase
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
open SigmaSingleReader

lemma Trio.cap (s : Trio c a w b) (t : Rules x c B) (d : ¬a ∣ σ 1 a)
    (v : den c 0 n ≤ 2^m) :
    count c n a ≤ m+B^2*(count c n w+count c n b) := by
  obtain ⟨p,h,r⟩ := SigmaAlphabetCosts.positive (Nat.zero_lt_of_lt s.high) d
  have l (j) (u : fee p (c j) < 0) : c j ∈ ({w,b} : Finset ℕ) := by
    rcases s.cover j with f|f|f
    · rw [f] at u;omega
    · simp [f]
    simp [f]
  have z := debit t r l n
  have q := ceiling t.path h v
  have y : tally c {w,b} n=count c n w+count c n b := by
    unfold tally count
    rw [←sum_card_fiberwise_eq_card_filter]
    simp [s.wb]
  rw [y] at z
  omega

lemma Trio.only (s : Trio c a w b) (t : Rules x c B)
    (g : p.Prime) (r : p ∣ a) (z : p ∣ w) (f : a ∣ σ 1 a) :
    ∀ i,c i=a → c (i+1)=b := by
  intro i e
  exact ((s.cover _).resolve_left (t.no_edge ⟨p,g,r.trans f,r⟩ e)).resolve_left
    (t.no_edge ⟨p,g,r.trans f,z⟩ e)

theorem Trio.forced (s : Trio c a w b) (t : Rules x c B) (u : Mild c)
    (g : p.Prime) (r : p ∣ a) (z : p ∣ w)
    (e : ∀ i,c i=w → c (i+1)=b) (f : ∀ i,c i ≠ b → ¬ Sends (c i) b) :
    b ∣ σ 1 b := by
  by_contra l
  obtain ⟨m,y,v⟩ := u (6+B^2*3) 0
  let n := (6+B^2*3)*m
  have h := v n le_rfl
  have j := alone t s.low f l h
  have k := exits e n
  have a' := s.total n
  have q : n=6*m+B^2*(3*m) := by unfold n;ring
  by_cases d : a ∣ σ 1 a
  · have := exits (s.only t g r z d) n
    omega
  have i := s.cap t d h
  have := Nat.mul_le_mul_left (B^2) (show count c n w+count c n b ≤ 3*m by omega)
  omega

#print axioms Trio.cap
#print axioms Trio.only
#print axioms Trio.forced
end
end SigmaAlphabetPhase

/-! Two compulsory opposite transitions would be periodic. An integral letter with an exclusive prime is detected by its residue. -/

namespace SigmaAlphabetPhase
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
open SigmaSingleReader

lemma cycle (t : Rules x c B) (l : c i=w)
    (e : ∀ i,c i=w → c (i+1)=b) (f : ∀ i,c i=b → c (i+1)=w) : False := by
  have r (n : ℕ) :
      (c (i+n)=w ∧ c (i+2+n)=w) ∨ (c (i+n)=b ∧ c (i+2+n)=b) := by
    induction n with
    | zero => exact Or.inl ⟨l,f _ (e _ l)⟩
    | succ n ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc]
      rcases ih with ⟨p,q⟩|⟨p,q⟩
      · exact Or.inr ⟨e _ p,e _ q⟩
      exact Or.inl ⟨f _ p,f _ q⟩
  apply t.sep i (i+2) (by omega)
  intro d n _
  rcases r n with ⟨p,q⟩|⟨p,q⟩ <;> exact p.trans q.symm

lemma Trio.private_prime (s : Trio c a w b) (t : Rules x c B)
    (u : Mild c) (z : Extracts x c M) (d : b ∣ σ 1 b)
    (g : p.Prime) (y : p ∣ b) (l : ¬p ∣ a) (r : ¬p ∣ w) : False := by
  have v (i) : p ∣ c i ↔ c i=b := by
    constructor
    · intro h
      rcases s.cover i with e|e|e
      · exact (l (e ▸ h)).elim
      · exact (r (e ▸ h)).elim
      exact e
    intro e;exact e.symm ▸ y
  exact (marks_of_reset t z g (y.trans d) v).impossible t u z s.cover
    (Nat.zero_lt_of_lt s.high) (Nat.zero_lt_of_lt s.mid) s.aw

#print axioms cycle
#print axioms Trio.private_prime
end
end SigmaAlphabetPhase

/-! A prime shared by two letters forces both of them to lead to the third letter. -/

namespace SigmaAlphabetPhase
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
open SigmaSingleReader

lemma Trio.swap (s : Trio c a w b) : Trio c a b w :=
  ⟨fun i => by rcases s.cover i with h|h|h <;> simp [h],
    s.ab,s.aw,s.wb.symm,s.high,s.low,s.mid⟩

lemma Trio.shared (s : Trio c a w b) (t : Rules x c B)
    (u : Mild c) (z : Extracts x c M) (g : p.Prime)
    (r : p ∣ a) (v : p ∣ w) (m : p ∣ σ 1 w) (l : ¬p ∣ b) :
    ∃ j,c j=a ∧ c (j+1)=b := by
  by_contra! f
  have d (i) : ¬p ∣ c i ↔ c i=b := by
    constructor
    · intro h
      rcases s.cover i with e|e|e
      · exact (h (e.symm ▸ r)).elim
      · exact (h (e.symm ▸ v)).elim
      exact e
    intro e;rw [e];exact l
  exact (marks_of_omit t z g m s.cover d f).impossible t u z s.cover
    (Nat.zero_lt_of_lt s.high) (Nat.zero_lt_of_lt s.mid) s.aw

lemma Trio.no_pair (s : Trio c a w b) (t : Rules x c B)
    (u : Mild c) (z : Extracts x c M) (h : c i=w)
    (e : ∀ j,c j=w → c (j+1)=b) (f : w ∣ σ 1 w) (d : b ∣ σ 1 b) : False := by
  obtain ⟨p,g,v⟩ := Nat.exists_prime_and_dvd s.low.ne'
  have l : ¬p ∣ w := fun y => t.no_edge ⟨p,g,y.trans f,v⟩ h (e i h)
  by_cases r : p ∣ a
  · apply cycle t h e
    intro j q
    exact ((s.cover _).resolve_left (t.no_edge ⟨p,g,v.trans d,r⟩ q)).resolve_right
      (t.no_edge ⟨p,g,v.trans d,v⟩ q)
  exact s.private_prime t u z d g v r l

#print axioms Trio.swap
#print axioms Trio.shared
#print axioms Trio.no_pair
end
end SigmaAlphabetPhase

/-! An integral slope is impossible in a separated three-letter word with small prefix denominators. -/

namespace SigmaAlphabetPhase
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
open SigmaSingleReader

theorem Trio.impossible (s : Trio c a w b) (t : Rules x c B)
    (u : Mild c) (z : Extracts x c M) (h : c i=w) (y : c (i+1)=b)
    (d : w ∣ σ 1 w) : False := by
  obtain ⟨p,g,v⟩ := Nat.exists_prime_and_dvd s.mid.ne'
  have l : ¬p ∣ b := fun r => t.no_edge ⟨p,g,v.trans d,r⟩ h y
  by_cases r : p ∣ a
  · obtain ⟨j,k,m⟩ := s.shared t u z g r v (v.trans d) l
    have e (n) (q : c n=w) : c (n+1)=b :=
      ((s.cover _).resolve_left (t.no_edge ⟨p,g,v.trans d,r⟩ q)).resolve_left
        (t.no_edge ⟨p,g,v.trans d,v⟩ q)
    apply s.no_pair t u z h e d
    apply s.forced t u g r v e
    intro n ne f
    rcases s.cover n with a'|w'|b'
    · rw [a'] at f
      exact t.no_edge f k m
    · rw [w'] at f
      exact t.no_edge f h y
    exact ne b'
  exact s.swap.private_prime t u z d g v r l

theorem nonintegral (t : Rules x c B) (g : ∀ i,1 < c i)
    (u : Mild c) (z : Extracts x c M) (e : Escape c)
    (v : S.card ≤ 3) (m : ∀ i,c i ∈ S) : Nonintegral c := by
  intro i d
  obtain ⟨p,y,h⟩ := Nat.exists_prime_and_dvd (g i).ne'
  have l := t.no_edge ⟨p,y,h.trans d,h⟩ (show c i=c i from rfl)
  have r : ∃ j,c j ≠ c i ∧ c j ≠ c (i+1) := by
    by_contra! k
    have b (j) : c j ∈ ({c i,c (i+1)} : Finset ℕ) :=
      mem_insert.mpr (or_iff_not_imp_left.mpr fun q => mem_singleton.mpr (k j q))
    have a := minimum t b e u
    simp [l.symm] at a
  obtain ⟨j,a,b⟩ := r
  have s : Trio c (c j) (c i) (c (i+1)) :=
    ⟨three v m a b l.symm,a,b,l.symm,g j,g i,g _⟩
  exact s.impossible t u z rfl rfl d

#print axioms Trio.impossible
#print axioms nonintegral
end
end SigmaAlphabetPhase

/-! The three-letter case is excluded without any assumption on prime powers or on the individual slopes. -/

namespace SigmaAlphabetPhase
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
open SigmaSingleReader

theorem extracts (o : Orbit x) (h : ∀ i,repeats x a i ≤ B)
    (d : B^4 < x a) :
    Extracts (fun i => x (a+i)) (chunks x a) (B^2).factorial := by
  intro i
  obtain ⟨u,v,_,⟨p,g,t,_,f⟩,_⟩ := SigmaPlover.tail o h d i
  exact read_gcd (Nat.zero_lt_of_lt u) v g t f

theorem four (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (d : B^4 < x a)
    (u : Mild (chunks x a)) (m : ∀ i,chunks x a i ∈ S) : 4 ≤ S.card := by
  by_contra! l
  have r := nonintegral (rules o h d) (fun i => (SigmaPlover.tail o h d i).1) u
    (extracts o h d) (any_start o h) (by omega : S.card ≤ 3) m
  exact l.not_ge (SigmaAlphabetExit.four o h d u m r)

theorem four_ratios (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (d : B^4 < x a)
    (u : Mild (chunks x a)) (m : ∀ i,repeats x a i ∈ S) : 4 ≤ S.card := by
  have v (i) : chunks x a i ∈ S.image block :=
    mem_image.mpr ⟨_,m i,(SigmaPlover.project o).symm⟩
  exact (four o h d u v).trans card_image_le

#print axioms extracts
#print axioms four
#print axioms four_ratios
end
end SigmaAlphabetPhase
