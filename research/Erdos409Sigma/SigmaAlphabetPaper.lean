import SigmaAlphabetRunsPaper
import SigmaSkuaPaper

/-! Small cofactor alphabets under the original unitary-divisor assumptions. -/

/-! Cofactor alphabet restrictions at the exact hypotheses of the original iterate. -/

namespace SigmaAlphabet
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
open SigmaAlphabetRuns SigmaWarbler

def Conditions (c : ℕ → ℕ) := ∀ S : Finset ℕ,(∀ i,c i ∈ S) →
  3 ≤ S.card ∧ ((∀ i,IsPrimePow (c i)) → 4 ≤ S.card) ∧
  (S.card ≤ 3 → Nonintegral c → Extreme c)

theorem conditions (o : Orbit x) (h : ∀ i,repeats x a i ≤ B)
    (z : ¬Superlinear (repeats x a)) (d : B^4 < x (a+b)) :
    Conditions (chunks x (a+b)) := by
  have s (i : ℕ) : repeats x (a+b) i ≤ B := by
    simpa only [repeats,Nat.add_assoc] using h (b+i)
  have u := SigmaSkua.convert_slow (SigmaStarling.necessary o h z d).2.2.2
  exact fun _ m => ⟨minimum (rules o s d) m (any_start o s) u,
    four o s d u m,fun v => extreme o s d u v m⟩

theorem direct (n : ℕ) (hn : 1 < n)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i,Squarefree (x i)) ∨ ∀ a B : ℕ,(∀ i,repeats x a i ≤ B) →
      Superlinear (repeats x a) ∨ ∀ b : ℕ,B^4 < x (a+b) →
        Conditions (chunks x (a+b)) := by
  intro x
  by_cases done : ∃ i,Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  exact Or.inr fun _ _ h => or_iff_not_imp_left.mpr fun z _ d => conditions o h z d

#print axioms Conditions
#print axioms conditions
#print axioms direct
end
end SigmaAlphabet
