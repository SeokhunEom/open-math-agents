import SigmaAukPaper

/-! Uniformly large reduced denominators in every bounded tail of the ratio sequence. -/

/-! Transfer equality of two residues along a matched interval using only its reduced denominator. -/

namespace SigmaPuffin
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}

lemma den_pos (w : Walk c x) (i d : ℕ) : 0 < den c i d :=
  Nat.div_pos (Nat.gcd_le_right _ (w.bottom_pos i d))
    (Nat.gcd_pos_of_pos_right _ (w.bottom_pos i d))

lemma transfer (w : Walk c x) (e : Match c i j d) (u : den c i d ∣ D)
    (a : x i ≡ x j [MOD D*M]) : x (i+d) ≡ x (j+d) [MOD M] := by
  have h : x i ≡ x j [MOD den c i d*M] := a.of_dvd (mul_dvd_mul_right u M)
  apply Nat.ModEq.mul_left_cancel' (den_pos w i d).ne'
  apply (h.symm.mul_left (num c i d)).add_left_cancel
  rw [w.diff e]

def Reads (x c : ℕ → ℕ) (M : ℕ) :=
  ∀ i j, x i ≡ x j [MOD M] → c i=c j

lemma follow (w : Walk c x) (u : Reads x c M)
    (a : x i ≡ x j [MOD D*M]) (v : ∀ d,d < l → den c i d ∣ D) : Match c i j l := by
  induction l with
  | zero => exact fun _ t => by omega
  | succ l ih =>
    have e := ih (fun d h => v d (by omega))
    exact e.snoc (u _ _ (transfer w e (v l (by omega)) a))

#print axioms den_pos
#print axioms transfer
#print axioms Reads
#print axioms follow
end
end SigmaPuffin

/-! On a sufficiently late bounded tail the letter is recovered from the residue of the term. -/

namespace SigmaPuffin
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}

lemma read_gcd (h : 0 < b) (e : b ≤ B) (g : p.Prime) (v : B < p) (f : n=b*p) :
    n.gcd B.factorial=b := by
  have t := g.coprime_iff_not_dvd.mpr (mt g.dvd_factorial.mp v.not_ge)
  rw [f,mul_comm,t.gcd_mul_left_cancel,Nat.gcd_eq_left (Nat.dvd_factorial h e)]

lemma read_tail (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (d : B^4 < x a) :
    Reads (fun i => x (a+i)) (chunks x a) (B^2).factorial := by
  have eq (i : ℕ) : (x (a+i)).gcd (B^2).factorial = chunks x a i := by
    obtain ⟨u,v,_,⟨p,g,t,_,f⟩,_⟩ := SigmaPlover.tail o h d i
    exact read_gcd (Nat.zero_lt_of_lt u) v g t f
  intro i j u
  exact (eq i).symm.trans (u.gcd_eq.trans (eq j))

lemma walk_tail (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (d : B^4 < x a) :
    Walk (chunks x a) (fun i => x (a+i)) :=
  ⟨fun i => Nat.zero_lt_of_lt (SigmaPlover.tail o h d i).1,
    fun i => (SigmaPlover.tail o h d i).2.2.2.2⟩

#print axioms read_gcd
#print axioms read_tail
#print axioms walk_tail
end
end SigmaPuffin

/-! No two suffixes of a bounded repeated-factor word have identical cofactor labels. -/

namespace SigmaPuffin
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}

def Separate (c : ℕ → ℕ) :=
  ∀ i j, i < j → (∀ l, Match c i j l) → False

lemma separate_tail (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) :
    Separate (chunks x a) := by
  intro i j gij m
  have r : Returns (fun k => body (x ((a+i)+k))) := by
    intro l
    refine ⟨j-i,by omega,fun k e => ?_⟩
    change body (x (a+i+(0+k)))=body (x (a+i+(j-i+k)))
    rw [show a+i+(0+k)=a+(i+k) by omega,show a+i+(j-i+k)=a+(j+k) by omega]
    exact m l k e
  obtain ⟨k,_,v⟩ := r.unbounded (shift o (a+i)) B 0
  rw [Nat.add_assoc] at v
  exact v.not_ge (h (i+k))

def Clears (c : ℕ → ℕ) (D i : ℕ) := ∀ d, den c i d ∣ D

theorem collision (w : Walk c x) (u : Reads x c M) (s : Separate c)
    (a : x i ≡ x j [MOD D*M]) (v : Clears c D i) : i=j := by
  have f (l) : Match c i j l := follow w u a (fun d _ => v d)
  rcases lt_trichotomy i j with t|t|t
  · exact (s i j t f).elim
  · exact t
  · exact (s j i t (fun l => (f l).symm)).elim

#print axioms Separate
#print axioms separate_tail
#print axioms Clears
#print axioms collision
end
end SigmaPuffin

/-! Only finitely many starting positions can have all reduced denominators dividing a fixed positive integer. -/

namespace SigmaPuffin
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}

theorem finite (w : Walk c x) (u : Reads x c M) (s : Separate c)
    (m : 0 < M) (v : 0 < D) :
    {i | Clears c D i}.Finite ∧ {i | Clears c D i}.ncard ≤ D*M := by
  let f := fun i => x i % (D*M)
  have h : Set.MapsTo f {i | Clears c D i} (Set.Iio (D*M)) :=
    fun _ _ => Nat.mod_lt _ (Nat.mul_pos v m)
  have t : Set.InjOn f {i | Clears c D i} :=
    fun _ a _ _ e => collision w u s e a
  have g := Set.finite_Iio (D*M)
  refine ⟨Set.Finite.of_injOn h t g,?_⟩
  exact (Set.ncard_le_ncard_of_injOn f (fun _ a => h a) t g).trans_eq (Set.ncard_Iio_nat _)

theorem far (w : Walk c x) (u : Reads x c M) (s : Separate c)
    (m : 0 < M) (v : 0 < D) :
    ∃ A,∀ i,A ≤ i → ¬Clears c D i := by
  obtain ⟨a,f⟩ := (finite w u s m v).1.bddAbove
  exact ⟨a+1,fun i hi e => (show i ≤ a from f (show i ∈ {i | Clears c D i} from e)).not_gt hi⟩

#print axioms finite
#print axioms far
end
end SigmaPuffin

/-! The first failure for a residue class works simultaneously at every occurrence of the class. -/

namespace SigmaPuffin
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}

lemma witness (w : Walk c x) (u : Reads x c M) (f : ¬Clears c D i) :
    ∃ d,∀ j,x i ≡ x j [MOD D*M] → ¬den c j d ∣ D := by
  unfold Clears at f
  push Not at f
  let d := Nat.find f
  have z : ¬den c i d ∣ D := Nat.find_spec f
  have t (b) (e : b < d) : den c i b ∣ D := not_not.mp (Nat.find_min f e)
  refine ⟨d,fun j a => ?_⟩
  obtain ⟨y,b,_⟩ := (follow w u a t).parameters
  unfold den at z ⊢
  rwa [←y,←b]

theorem uniform (w : Walk c x) (u : Reads x c M) (m : 0 < M) (v : 0 < D) :
    ∃ L,∀ i,¬Clears c D i → ∃ d,d ≤ L ∧ ¬den c i d ∣ D := by
  have pick (k : ℕ) : ∃ d,∀ i,x i % (D*M)=k → ¬Clears c D i → ¬den c i d ∣ D := by
    by_cases h : ∃ i,x i % (D*M)=k ∧ ¬Clears c D i
    · obtain ⟨i,e,t⟩ := h
      obtain ⟨d,s⟩ := witness w u t
      exact ⟨d,fun j a _ => s j (e.trans a.symm)⟩
    exact ⟨0,fun i a b => (h ⟨i,a,b⟩).elim⟩
  choose f z using pick
  refine ⟨(range (D*M)).sup f,fun i g => ⟨f (x i % (D*M)),?_,z _ i rfl g⟩⟩
  exact Finset.le_sup (f:=f) (mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos v m)))

#print axioms witness
#print axioms uniform
end
end SigmaPuffin

/-! Every sufficiently late block has a bounded-length prefix with a denominator above any fixed bound. -/

namespace SigmaPuffin
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}

def Escape (c : ℕ → ℕ) :=
  ∀ K,∃ A L,∀ i,A ≤ i → ∃ d,d ≤ L ∧ K < den c i d

theorem escape (w : Walk c x) (u : Reads x c M) (s : Separate c)
    (m : 0 < M) : Escape c := by
  intro K
  obtain ⟨A,g⟩ := far w u s m (Nat.factorial_pos K)
  obtain ⟨L,z⟩ := uniform w u m (Nat.factorial_pos K)
  refine ⟨A,L,fun i e => ?_⟩
  obtain ⟨d,a,t⟩ := z i (g i e)
  exact ⟨d,a,lt_of_not_ge (fun y => t (Nat.dvd_factorial (den_pos w i d) y))⟩

theorem bound (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (z : B^4 < x a)
    (v : 0 < D) :
    {i | Clears (chunks x a) D i}.Finite ∧
    {i | Clears (chunks x a) D i}.ncard ≤ D*(B^2).factorial :=
  finite (walk_tail o h z) (read_tail o h z) (separate_tail o h) (Nat.factorial_pos _) v

theorem late (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (z : B^4 < x a) :
    Escape (chunks x a) :=
  escape (walk_tail o h z) (read_tail o h z) (separate_tail o h) (Nat.factorial_pos _)

#print axioms Escape
#print axioms escape
#print axioms bound
#print axioms late
end
end SigmaPuffin

/-! The uniform conclusion holds at any bounded starting point, and on every limit word of the tail. -/

namespace SigmaPuffin
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}

lemma place {y : ℕ → ℕ} (e : ∀ t,t < d → c (i+t)=y (j+t)) :
    bottom c i d=bottom y j d ∧ topCoeff c i d=topCoeff y j d := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨u,v⟩ := ih (fun t h => e t (by omega))
    simp only [bottom,topCoeff,u,v,e d (by omega),and_self]

lemma same {y : ℕ → ℕ} (e : ∀ t,t < d → c (i+t)=y (j+t)) :
    den c i d = den y j d := by
  obtain ⟨u,v⟩ := place e
  rw [den,den,u,v]

theorem any_start (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) :
    Escape (chunks x a) := by
  let b := B^4+1
  have hb : B^4 < x (a+b) :=
    lt_of_lt_of_le (by change B^4 < a+b;unfold b;omega) (o.increasing.id_le _)
  have t (i) : repeats x (a+b) i ≤ B := by
    unfold repeats
    rw [Nat.add_assoc]
    exact h (b+i)
  intro K
  obtain ⟨A,L,f⟩ := late o t hb K
  refine ⟨b+A,L,fun i e => ?_⟩
  obtain ⟨d,u,v⟩ := f (i-b) (by omega)
  refine ⟨d,u,?_⟩
  apply v.trans_eq
  apply same
  intro k _
  unfold chunks
  rw [show a+b+(i-b+k)=a+(i+k) by omega]

def Limit (c y : ℕ → ℕ) := ∀ l A,∃ i,A ≤ i ∧ ∀ t,t < l → c (i+t)=y t

theorem on_limits (h : Escape c) (K : ℕ) :
    ∃ L,∀ y,Limit c y → ∀ j,∃ d,d ≤ L ∧ K < den y j d := by
  obtain ⟨A,L,g⟩ := h K
  refine ⟨L,fun y f j => ?_⟩
  obtain ⟨i,v,s⟩ := f (j+L) A
  obtain ⟨d,l,t⟩ := g (i+j) (by omega)
  refine ⟨d,l,t.trans_eq (same ?_)⟩
  intro b e
  rw [Nat.add_assoc]
  exact s (j+b) (by omega)

#print axioms place
#print axioms same
#print axioms any_start
#print axioms Limit
#print axioms on_limits
end
end SigmaPuffin

/-! The two consequences under the original unitary-divisor hypotheses. -/

namespace SigmaPuffin
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}

theorem direct (n : ℕ) (hn : 1 < n)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i,Squarefree (x i)) ∨ ∀ a : ℕ,
      ((∀ B,(∀ i,repeats x a i ≤ B) → Isolated (repeats x a) ∧ Escape (chunks x a)) ∧
       (Returns (chunks x a) → ∀ P : Finset ℕ,
         (∀ p ∈ P,Simple (fun i => x (a+i)) p) → ∀ k l m : ℕ,
         ∃ d,m ≤ d ∧ Match (chunks x a) 0 d l ∧
           (∏ p ∈ P,p)^k ∣ num (chunks x a) 0 d)) := by
  intro x
  by_cases done : ∃ i,Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  exact Or.inr fun a => ⟨fun _ h => ⟨separate o a h,any_start o h⟩,
    fun r _ f => all_powers (shift o a) r f⟩

#print axioms direct
end
end SigmaPuffin
