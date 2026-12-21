import SigmaDunlinAll
import SigmaStarlingPaper

/-! The simultaneous frequency obstruction in a counterexample to R2.H2. -/

namespace SigmaDunlin
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaExtension SigmaPlover SigmaWarbler

lemma den_eq (c : ℕ → ℕ) (i : ℕ) : den c i=SigmaFantail.den c i := by
  have w : (∏ j ∈ range i,c j)=bottom c 0 i ∧ total c (range i)=topCoeff c 0 i := by
    unfold total
    induction i with
    | zero => simp [bottom,topCoeff]
    | succ i ih =>
      rw [prod_range_succ,prod_range_succ,ih.1,ih.2,bottom,topCoeff,zero_add]
      exact ⟨rfl,rfl⟩
  rw [den,w.1,w.2]
  rfl

lemma chain (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (y : B^4 < x a)
    (u : B^2 ≤ 2^K) (n : ℕ) : Chain (chunks x a) K n := by
  have e := SigmaPlover.tail o h y
  refine ⟨fun i _ => (e i).1,fun i _ => (e i).2.1.trans u,fun i _ => ?_⟩
  obtain ⟨p,r,_,w,s⟩ := (e i).2.2.2.1
  obtain ⟨q,_,_,_,t⟩ := (e (i+1)).2.2.2.1
  refine ⟨p,q,w,?_⟩
  have g := o.step (a+i)
  have v := sigma_ge (o.pos (a+i))
  have z : x (a+(i+1))+1=σ 1 (x (a+i)) := by rw [←Nat.add_assoc];omega
  rw [t,s,isMultiplicative_sigma.map_mul_of_coprime w,show σ 1 p=p+1 from by
    simpa [sum_range_succ,add_comm] using
      (show σ 1 (p^1)=∑ r∈range (1+1),p^r from sigma_one_apply_prime_pow r)] at z
  exact z.symm

def Spread (K : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ L T : ℕ,∃ m> T,∀ j : ℕ,m≤ j → j≤ L*m →
    ∀ ℓ : ℕ,ℓ.Prime → 3≤ℓ → j < (exceptions ℓ c (span K*j)).card

theorem spread (o : Orbit x) (h : ∀ i,repeats x a i ≤ B)
    (v : ¬Superlinear (repeats x a)) (y : B^4 < x (a+b)) (u : B^2 ≤ 2^K) :
    Spread K (chunks x (a+b)) := by
  have w (i : ℕ) : repeats x (a+b) i ≤ B := by
    simpa only [repeats,Nat.add_assoc] using h (b+i)
  intro L T
  obtain ⟨m,g,r⟩ := (SigmaStarling.necessary o h v y).2.2.2 (span K*L) T
  refine ⟨m,g,fun j t s ℓ l p => frequency (m:=j) (chain o w y u _) ?_ (by omega) l p⟩
  rw [den_eq]
  exact (r _ (by rw [mul_assoc];exact Nat.mul_le_mul_left _ s)).trans
    (Nat.pow_le_pow_right (by decide) t)

theorem direct (z : ℕ) (hz : 1 < z)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] z=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] z
    (∃ i,Squarefree (x i)) ∨ (∀ a B : ℕ,(∀ i,repeats x a i ≤ B) →
      Superlinear (repeats x a) ∨ ∀ b K : ℕ,B^4 < x (a+b) → B^2≤2^K →
        Spread K (chunks x (a+b))) := by
  intro x
  by_cases done : ∃ i,Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hz
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  exact Or.inr fun a B p => or_iff_not_imp_left.mpr fun v b K y u => spread o p v y u

#print axioms den_eq
#print axioms chain
#print axioms Spread
#print axioms spread
#print axioms direct
end
end SigmaDunlin
