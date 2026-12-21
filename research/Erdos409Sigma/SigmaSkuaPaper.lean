import SigmaGullPaper
import SigmaStarlingPaper

/-! Two prime powers occur frequently in both directions on every bounded tail of low factor complexity. -/

/-! Apply the small prefix bounds obtained from low factor complexity. -/

namespace SigmaSkua
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaPuffin SigmaTern SigmaWarbler
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}

lemma convert_slow (h : SigmaSkylark.Slow c) : Mild c := by
  intro H T
  obtain ⟨m,v,t⟩ := h H T
  refine ⟨m,v,fun i g => ?_⟩
  rw [den,Nat.gcd_comm]
  exact t i g

theorem necessary (o : Orbit x) (h : ∀ i,repeats x a i ≤ B)
    (z : ¬Superlinear (repeats x a)) (d : B^4 < x (a+b)) :
    TwoPrimes (chunks x (a+b)) (B^2) := by
  have r (i : ℕ) : repeats x (a+b) i ≤ B := by
    simpa only [repeats,Nat.add_assoc] using h (b+i)
  exact slow_tail o r d (convert_slow (SigmaStarling.necessary o h z d).2.2.2)

theorem direct (n : ℕ) (hn : 1 < n)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i,Squarefree (x i)) ∨ ∀ a B : ℕ,(∀ i,repeats x a i ≤ B) →
      Superlinear (repeats x a) ∨ ∀ b : ℕ,B^4 < x (a+b) →
        TwoPrimes (chunks x (a+b)) (B^2) := by
  intro x
  by_cases done : ∃ i,Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  exact Or.inr fun _ _ h => or_iff_not_imp_left.mpr fun z _ d => necessary o h z d

#print axioms convert_slow
#print axioms necessary
#print axioms direct
end
end SigmaSkua

/-! Under low complexity both directions hold simultaneously for two fixed primes. -/

namespace SigmaSkua
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaPuffin SigmaTern SigmaWarbler SigmaGull
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}

theorem dual_necessary (o : Orbit x) (h : ∀ i,repeats x a i ≤ B)
    (z : ¬Superlinear (repeats x a)) (d : B^4 < x (a+b)) :
    Dual (chunks x (a+b)) (B^2) := by
  have r (i : ℕ) : repeats x (a+b) i ≤ B := by
    simpa only [repeats,Nat.add_assoc] using h (b+i)
  exact tail_dual o r d (convert_slow (SigmaStarling.necessary o h z d).2.2.2)

theorem dual_direct (n : ℕ) (hn : 1 < n)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i,Squarefree (x i)) ∨ ∀ a B : ℕ,(∀ i,repeats x a i ≤ B) →
      Superlinear (repeats x a) ∨ ∀ b : ℕ,B^4 < x (a+b) →
        Dual (chunks x (a+b)) (B^2) := by
  intro x
  by_cases done : ∃ i,Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  exact Or.inr fun _ _ h => or_iff_not_imp_left.mpr fun z _ d => dual_necessary o h z d

#print axioms dual_necessary
#print axioms dual_direct
end
end SigmaSkua
