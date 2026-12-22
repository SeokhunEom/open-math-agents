import SigmaDoveAll
import SigmaEiderAll

/-! Degrees four and seven are lower bounds for any large pair occurring in a long block of two squared primes. -/

namespace SigmaDove
noncomputable section
open Filter Finset Polynomial
open ArithmeticFunction SigmaExtension
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body)
open SigmaSora (Pair)
open SigmaAvocet (flip)

lemma both (P A B : ℚ[X]) (j : A≠0) (h : ¬Criteria P (B/A)) :
    ∃ ε : ℚ,0<ε ∧ ∃ N : ℕ,∀ q r : ℕ,Pair q r → N≤ q+r →
      ∀ x : ℚ,P.eval x=q → ε ≤ |B.eval x/A.eval x-r| := by
  obtain ⟨e,g,M,v⟩ := separated SigmaEider.escape j h
  obtain ⟨N,u⟩ := SigmaEider.large_first M
  refine ⟨e,g,N,?_⟩
  intro q r w l
  exact v _ _ (u q r w l) (u r q (flip w) (by omega)) w

theorem forced (P R : ℚ[X]) (l : P.natDegree≤R.natDegree) :
    ∃ N : ℕ, ∀ q r : ℕ,Pair q r → N≤ q+r → ∀ x : ℚ,P.eval x=q → R.eval x=r →
      4≤P.natDegree ∧ 7≤R.natDegree ∧ 4 ∣ P.natDegree+R.natDegree ∧
      P.natDegree+2≤R.natDegree ∧ R.natDegree≤3*P.natDegree ∧ R.natDegree≠2*P.natDegree ∧
      (P.natDegree=4 → R.natDegree=12) ∧
      (2*P.natDegree<R.natDegree → 7≤(R-P^3).natDegree) ∧
      |P.leadingCoeff|^R.natDegree=|R.leadingCoeff|^P.natDegree := by
  by_cases h : Criteria P R
  · obtain ⟨p,r,d⟩ := small_side h l
    obtain ⟨⟨⟨_,_,⟨u,v⟩,t⟩,_,_,g,_⟩,_,_,e⟩ := h
    obtain ⟨q,k,j⟩ := g.use
    exact ⟨0,fun _ _ _ _ _ _ _ => ⟨p,r,e,by omega,q,k,fun a => (d a).1,fun a => (j a).2,v⟩⟩
  obtain ⟨e,g,N,u⟩ := both P 1 R one_ne_zero (by simpa using h)
  refine ⟨N,?_⟩
  intro q r w i x y z
  have t := u q r w i x y
  simp [z] at t
  exact (g.not_ge t).elim

theorem separate_run (P A B : ℚ[X]) (j : A≠0) (h : ¬Criteria P (B/A)) :
    ∃ ε : ℚ, 0<ε ∧ ∃ N : ℕ,
    ∀ n : ℕ, 1< n → (∀ i a b : ℕ, (fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
    let X := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i, Squarefree (X i)) ∨
    ∀ i l q r : ℕ, q.Prime → r.Prime → q≠r → N≤ q+r →
      (∀ j< l, body (X (i+j))=q^2*r^2) → 2*(σ 1 (q^2*r^2)-q^2*r^2) ≤ l →
      ∀ x : ℚ,P.eval x=q → ε ≤ |B.eval x/A.eval x-r| := by
  obtain ⟨ε,he,N,hN⟩ := both P A B j h
  refine ⟨ε,he,N,?_⟩
  intro n hn ok X
  by_cases done : ∃ i, Squarefree (X i)
  · exact Or.inl done
  have step (i : ℕ) : X (i+1)=σ 1 (X i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < X i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit X := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  right
  intro i l q r a b c d v w
  rw [SigmaSpoke.sigma_eval a b c] at w
  have h := SigmaSpoke.regular_of_run o v a b c w
  apply hN q r _ d
  exact ⟨a.one_lt,b.one_lt,(Nat.coprime_primes a b).mpr c,fun p hp hv =>
    h p hp (by rwa [←SigmaEider.gap_eq])⟩

#print axioms both
#print axioms forced
#print axioms separate_run
end
end SigmaDove
