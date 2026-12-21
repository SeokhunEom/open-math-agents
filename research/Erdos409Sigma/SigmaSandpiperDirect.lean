import SigmaSandpiperOrbit
import SigmaSandpiperTrillionAll

/-! The checked trillion bound under the original orbit and residue assumptions. -/

namespace SigmaSandpiper
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h e k m n i j d t u v B K : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}
open SigmaExtension SigmaPlover SigmaWarbler
variable {x : ℕ → ℕ} {D : ℕ}

theorem necessary (z : ℕ) (hz : 1 < z)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] z=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] z
    (∃ i,Squarefree (x i)) ∨ (∀ a B : ℕ,(∀ i,repeats x a i ≤ B) →
      Superlinear (repeats x a) ∨
      ((∀ b K : ℕ,B^4 < x (a+b) → B^2 ≤ 2^K →
        Many 1000000000000 K Trillion.mu (fun i => x (a+b+i))) ∧
      ∀ r : ℕ,∃ i≥ r,Hit 1000000000000 (x (a+i)) ∧ 1000000000000 < repeats x a i)) :=
  direct Trillion.verified z hz ok

theorem trillion (z : ℕ) (hz : 1 < z)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] z=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) (a : ℕ) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] z
    (∀ i,repeats x a i ≤ 1000000000000) → ¬Superlinear (repeats x a) →
    ∃ i,Squarefree (x i) :=
  bounded_ratio Trillion.verified z hz ok a

#print axioms necessary
#print axioms trillion
end
end SigmaSandpiper
