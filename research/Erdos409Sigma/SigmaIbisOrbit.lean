import SigmaIbisAll
import SigmaCurlewOrbit

/-! A restriction on exact exponents on admissible orbits for every certified table. -/

namespace SigmaIbis
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h e k m n i j d t u v B K : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}
open SigmaSandpiper (span)
open SigmaExtension SigmaPlover SigmaWarbler
variable {x : ℕ → ℕ} {D : ℕ}

def Many (D K : ℕ) (w x : ℕ → ℕ) :=
  ∀ L T : ℕ,∃ m> T,∀ j : ℕ,m≤ j → j≤ L*m → j<(hits D x (span K w*j)).card

theorem frequent (u : Complete D w) (o : Orbit x) (h : ∀ i,repeats x a i ≤ B)
    (v : ¬Superlinear (repeats x a)) (y : B^4 < x (a+b)) (j : B^2 ≤ 2^K) :
    Many D K w (fun i => x (a+b+i)) := by
  have s (i : ℕ) : repeats x (a+b) i ≤ B := by
    simpa only [repeats,Nat.add_assoc] using h (b+i)
  have z := (SigmaStarling.necessary o h v y).2.2.2
  intro L T
  obtain ⟨m,g,f⟩ := z (span K w*L) T
  refine ⟨m,g,fun k r t => many (m:=k) u (by omega)
    (SigmaDunlin.chain o s y j _).window (SigmaCurlew.test o s y _)
    (fun i _ => (SigmaPlover.tail o s y i).2.2.1) ?_ ?_ ?_⟩
  · intro i _ p
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    exact (SigmaCurlew.local_link o s y d).2.2
  · intro i _
    obtain ⟨p,j,_,r,d⟩ := (SigmaPlover.tail o s y i).2.2.2.1
    exact ⟨p,j,r,d⟩
  rw [SigmaDunlin.den_eq]
  exact (f _ (by rw [mul_assoc];exact Nat.mul_le_mul_left _ t)).trans
    (Nat.pow_le_pow_right (by decide) r)

lemma consequence (u : Complete D w) (o : Orbit x) (h : ∀ i,repeats x a i ≤ B)
    (v : ¬Superlinear (repeats x a)) :
    (∀ b K : ℕ,B^4 < x (a+b) → B^2 ≤ 2^K → Many D K w (fun i => x (a+b+i))) ∧
    ∀ r : ℕ,∃ i≥ r,Hit D (x (a+i)) ∧ D < repeats x a i := by
  refine ⟨fun b K y j => frequent u o h v y j,?_⟩
  intro r
  let b := B^4+r+1
  have y : B^4 < x (a+b) :=
    lt_of_lt_of_le (by unfold id b;omega) (o.increasing.id_le (a+b))
  obtain ⟨m,g,t⟩ := frequent u o h v y (Nat.lt_two_pow_self (n:=B^2)).le 1 0
  obtain ⟨j,s⟩ := card_pos.mp (g.trans (t m le_rfl (by simp)))
  have q : Hit D (x (a+b+j)) := (mem_filter.mp s).2
  refine ⟨b+j,by unfold b;omega,?_⟩
  rw [repeats,←Nat.add_assoc]
  exact ⟨q,q.size (Nat.zero_lt_of_lt (o.pos _))⟩

theorem direct (u : Complete D w) (z : ℕ) (hz : 1 < z)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] z=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] z
    (∃ i,Squarefree (x i)) ∨ (∀ a B : ℕ,(∀ i,repeats x a i ≤ B) →
      Superlinear (repeats x a) ∨
      ((∀ b K : ℕ,B^4 < x (a+b) → B^2 ≤ 2^K → Many D K w (fun i => x (a+b+i))) ∧
      ∀ r : ℕ,∃ i≥ r,Hit D (x (a+i)) ∧ D < repeats x a i)) := by
  intro x
  by_cases done : ∃ i,Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hz
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  exact Or.inr fun a B p => or_iff_not_imp_left.mpr (consequence u o p)

theorem restricted (u : Complete D w) (z : ℕ) (hz : 1 < z)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] z=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) (a B : ℕ) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] z
    (∀ i,repeats x a i ≤ B) → ¬Superlinear (repeats x a) →
    (∀ i,∀ p ∈ (x (a+i)).primeFactors, 5≤ p → 4≤ (x (a+i)).factorization p →
      Even ((x (a+i)).factorization p) → D< p^((x (a+i)).factorization p-1) →
        3∣(x (a+i)).factorization p+1) → ∃ i,Squarefree (x i) := by
  intro x h v l
  rcases direct u z hz ok with y|y
  · exact y
  obtain ⟨i,_,⟨p,j,t,r,d,k,s⟩,_⟩ := ((y a B h).resolve_left v).2 0
  exact (k (l i p j t r d s)).elim

#print axioms Many
#print axioms frequent
#print axioms consequence
#print axioms direct
#print axioms restricted
end
end SigmaIbis
