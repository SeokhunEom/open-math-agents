import SigmaBitternAll
import SigmaPuffinPaper

/-! Application to bounded tails of the sigma iteration: recurrent two-sided extensions must disconnect at arbitrarily large lengths if recurrent blocks have bounded gaps. -/

/- A bounded ratio gives a bounded affine recurrence, readable by residue, that escapes every sufficiently large fixed prime. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension (Orbit price sigma_ge rootOf)
open SigmaPlover (chunks repeats body block)

lemma bounds (o : Orbit x) (h : ∀ i,repeats x s i ≤ B) (v : B^4 < x s) :
    Bounds (chunks x s) (σ 1) price id (B^6+B^4+B^2) := by
  have r (i : ℕ) : σ 1 (chunks x s i) ≤ B^4 :=
    (SigmaOuzel.size o (s+i)).trans (Nat.pow_le_pow_left (h i) 4)
  refine ⟨fun i => Nat.zero_lt_of_lt (SigmaPlover.tail o h v i).1,fun i =>
    sigma_ge (SigmaPlover.tail o h v i).1,fun i => ?_,fun i => ?_⟩
  · have := r i
    omega
  obtain ⟨_,u,_⟩ := SigmaPlover.tail o h v i
  unfold price
  have q := r i
  have y : chunks x s i*(σ 1 (chunks x s i)-1) ≤ B^2*B^4 :=
    Nat.mul_le_mul u (by omega)
  rw [←pow_add,show 2+4=6 by rfl] at y
  omega

lemma avoid (o : Orbit x) (h : ∀ i,repeats x s i ≤ B) (v : B^4 < x s) :
    Avoid (fun i => x (s+i)) (B^6+B^4+B^2) := by
  intro p pr w
  refine ⟨B^2*p+1,?_⟩
  intro i e dv
  obtain ⟨l,u,_,⟨q,a,_,_,d⟩,_⟩ := SigmaPlover.tail o h v i
  change p ∣ x (s+i) at dv
  rw [d] at dv
  rcases pr.dvd_mul.mp dv with y|y
  · have := Nat.le_of_dvd (Nat.zero_lt_of_lt l) y
    omega
  have : p=q := (Nat.prime_dvd_prime_iff_eq pr a).mp y
  subst q
  have z : s+i ≤ x (s+i) := o.increasing.id_le (s+i)
  rw [d] at z
  exact (show B^2*p < s+i by omega).not_ge (z.trans (Nat.mul_le_mul_right p u))

theorem late (o : Orbit x) (h : ∀ i,repeats x s i ≤ B) (v : B^4 < x s)
    (e : Gaps (chunks x s)) : ∀ N,∃ n≥ N,Split (chunks x s) n := by
  have el : Law (chunks x s) (fun i => x (s+i)) (σ 1) price id :=
    (SigmaPuffin.walk_tail o h v).step
  rcases dichotomy (bounds o h v) el (fun i => Nat.zero_lt_of_lt (o.pos _))
    (SigmaPuffin.read_tail o h v) (Nat.factorial_pos _) (avoid o h v) e with
    ⟨J,d,t,z⟩|u
  · exfalso
    apply SigmaPuffin.separate_tail o h J (J+d) (by omega)
    intro n i _
    rw [show J+d+i=J+i+d by omega]
    exact z _ (by omega)
  exact u

#print axioms bounds
#print axioms avoid
#print axioms late
end
end SigmaBittern

/- Passing to a later starting point preserves bounded gaps. A split in the tail is also a split in the original recurrent language. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension (Orbit price sigma_ge rootOf)
open SigmaPlover (chunks repeats body block)

lemma Gaps.shift (h : Gaps c) (s : ℕ) : Gaps (fun i => c (s+i)) := by
  intro n
  obtain ⟨A,L,w⟩ := h n
  refine ⟨A,L,?_⟩
  intro i e j g
  obtain ⟨k,l,u,y⟩ := w (s+i) (by omega) (s+j) (by omega)
  refine ⟨k-s,by omega,by omega,?_⟩
  intro t b
  simp only [←Nat.add_assoc,Nat.add_sub_of_le (show s ≤ k by omega)]
  exact y t b

lemma Split.unshift (h : Split (fun i => c (s+i)) n) : Split c n := by
  obtain ⟨w,A,L,R,e,y⟩ := h
  refine ⟨s+w,s+A,L,R,?_,?_⟩
  · intro i b u
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ i by omega)
    rw [Nat.add_assoc s j 1,Nat.add_assoc s (j+1) n]
    apply e j (by omega)
    intro t v
    simp only [←Nat.add_assoc]
    exact u t v
  intro K
  obtain ⟨i,a,j,b,d,g,h₁,h₂⟩ := y K
  refine ⟨s+i,by omega,s+j,by omega,?_,?_,?_,?_⟩
  · intro t v
    simpa only [Nat.add_assoc] using d t v
  · intro t v
    simpa only [Nat.add_assoc] using g t v
  · simpa only [Nat.add_assoc] using h₁
  simpa only [Nat.add_assoc] using h₂

theorem necessary (o : Orbit x) (h : ∀ i,repeats x s i ≤ B)
    (e : Gaps (chunks x s)) : ∀ N,∃ n≥ N,Split (chunks x s) n := by
  let j := B^4+1
  have d : B^4 < x (s+j) := lt_of_lt_of_le (by dsimp [j]; omega) (o.increasing.id_le (s+j))
  have r : ∀ i,repeats x (s+j) i ≤ B := by
    intro i
    simpa only [repeats,Nat.add_assoc] using h (j+i)
  have f : chunks x (s+j)=fun i => chunks x s (j+i) := by
    funext i
    simp only [chunks,Nat.add_assoc]
  have u : Gaps (chunks x (s+j)) := by rw [f];exact e.shift j
  intro N
  obtain ⟨n,k,l⟩ := late o r d u N
  rw [f] at l
  exact ⟨n,k,l.unshift⟩

#print axioms Gaps.shift
#print axioms Split.unshift
#print axioms necessary
end
end SigmaBittern

/- The repeated part is equivalent to the alphabet of prime powers, including for connectivity of extension graphs. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension (Orbit price sigma_ge rootOf)
open SigmaPlover (chunks repeats body block)

open UniqueFactorizationMonoid (radical_dvd_self radical_dvd_radical radical_pow)
open SigmaExtension (rad)

lemma inverse (d : 0< t) : rootOf (block t)=t := by
  have r : 0< rad t := Nat.radical_pos t
  have h : block t ∣ t^2 := by
    rw [sq]
    exact mul_dvd_mul_left _ (show rad t ∣ t from radical_dvd_self)
  have a := radical_dvd_radical h (pow_pos d 2).ne'
  rw [radical_pow _ (by decide : 2≠0)] at a
  have z : rad (block t)=rad t := Nat.dvd_antisymm a
    (radical_dvd_radical (Nat.dvd_mul_right t (rad t)) (mul_pos d r).ne')
  unfold rootOf
  rw [z,block,Nat.mul_div_cancel _ r]

lemma pair (o : Orbit x) :
    Same (chunks x s) i j n ↔ Same (repeats x s) i j n := by
  have r (k : ℕ) : rootOf (chunks x s k)=repeats x s k := by
    rw [SigmaPlover.project o]
    exact inverse (SigmaPlover.positive (Nat.zero_lt_of_lt (o.pos _)))
  constructor
  · intro h t l
    exact (r _).symm.trans ((congrArg rootOf (h t l)).trans (r _))
  intro h t l
  rw [SigmaPlover.project o,SigmaPlover.project o,h t l]

lemma chunks_gaps (o : Orbit x) (e : Gaps (repeats x s)) : Gaps (chunks x s) := by
  intro n
  obtain ⟨A,L,v⟩ := e n
  refine ⟨A,L,?_⟩
  intro i u j t
  obtain ⟨k,a,b,l⟩ := v i u j t
  exact ⟨k,a,b,(pair o).mpr l⟩

lemma broken (o : Orbit x) (h : Split (chunks x s) n) : Split (repeats x s) n := by
  obtain ⟨w,A,L,R,e,y⟩ := h
  refine ⟨w,A,L ∘ block,R ∘ block,?_,?_⟩
  · intro i g b
    simpa only [comp_apply,SigmaPlover.project o] using e i g ((pair o).mpr b)
  intro K
  obtain ⟨i,a,j,b,d,g,h₁,h₂⟩ := y K
  refine ⟨i,a,j,b,(pair o).mp d,(pair o).mp g,?_,?_⟩
  · simpa only [comp_apply,SigmaPlover.project o] using h₁
  simpa only [comp_apply,SigmaPlover.project o] using h₂

#print axioms inverse
#print axioms pair
#print axioms chunks_gaps
#print axioms broken
end
end SigmaBittern

/- For the sigma iteration, bounded gaps force arbitrarily long words with disconnected extension graphs in either coding. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension (Orbit price sigma_ge rootOf)
open SigmaPlover (chunks repeats body block)

theorem ratios (o : Orbit x) (h : ∀ i,repeats x s i ≤ B)
    (e : Gaps (repeats x s)) : ∀ N,∃ n≥ N,Split (repeats x s) n := by
  intro N
  obtain ⟨n,d,u⟩ := necessary o h (chunks_gaps o e) N
  exact ⟨n,d,broken o u⟩

theorem direct (n : ℕ) (hn : 1 < n)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i,Squarefree (x i)) ∨ ∀ s B,(∀ i,repeats x s i ≤ B) →
      (Gaps (repeats x s) → ∀ N,∃ l≥ N,Split (repeats x s) l) ∧
      (Gaps (chunks x s) → ∀ N,∃ l≥ N,Split (chunks x s) l) := by
  intro x
  by_cases done : ∃ i,Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  exact Or.inr fun _ _ h => ⟨ratios o h,necessary o h⟩

#print axioms ratios
#print axioms direct
end
end SigmaBittern
