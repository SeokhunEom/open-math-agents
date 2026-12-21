import SigmaCurlewAll
import SigmaDunlinOrbit

/-! Frequent prime powers on bounded tails with a subsequence of linear factor complexity. -/

/- Residues at consecutive large iterates of a bounded-ratio orbit. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaExtension SigmaPlover SigmaWarbler

lemma local_link (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (y : B^4 < x a) (i : ℕ) :
    (¬3∣σ 1 (chunks x a i)) ∧
    (σ 1 (chunks x a i) ≡ 2 [MOD 3] → 3∣chunks x a (i+1)) ∧
    ¬2∣chunks x a (i+1) := by
  have z := SigmaPlover.tail o h y
  obtain ⟨p,r,j,w,s⟩ := (z i).2.2.2.1
  obtain ⟨q,f,j',_,k⟩ := (z (i+1)).2.2.2.1
  have t := (z i).1.trans_le (z i).2.1
  have g : 4≤ B^2 := by
    exact Nat.pow_le_pow_left (show 2≤ B by
      by_contra! u
      interval_cases B <;> simp at t) 2
  have u := o.ok (a+i) p (chunks x a i) (s.trans (mul_comm ..)) w.symm
  have v := o.ok (a+(i+1)) (x (a+(i+1))) 1 (by simp) (by simp)
  simp only [mem_insert,mem_singleton] at u v
  have cp : ¬3∣p := fun d => by have := (Nat.dvd_prime r).mp d;omega
  have cq : ¬3∣q := fun d => by have := (Nat.dvd_prime f).mp d;omega
  have P : p%3=1 := by omega
  have m := o.step (a+i)
  have a₀ := sigma_ge (o.pos (a+i))
  have e : x (a+(i+1))+1=σ 1 (x (a+i)) := by rw [←Nat.add_assoc];omega
  rw [s,isMultiplicative_sigma.map_mul_of_coprime w,show σ 1 p=p+1 from by
    simpa [sum_range_succ,add_comm] using
      (show σ 1 (p^1)=∑ r∈range (1+1),p^r from sigma_one_apply_prime_pow r)] at e
  refine ⟨fun j => ?_,fun t => ?_,fun d => ?_⟩
  · have l := dvd_mul_of_dvd_left j (p+1)
    rw [←e] at l
    omega
  · have h := t.mul (show p+1 ≡ 2 [MOD 3] from by unfold Nat.ModEq;omega)
    rw [←e] at h
    have i : 3∣x (a+(i+1)) := by unfold Nat.ModEq at h;omega
    rw [k] at i
    exact (Nat.prime_three.dvd_mul.mp i).resolve_right cq
  · have t := r.eq_two_or_odd
    have b := dvd_mul_of_dvd_right (show 2∣p+1 by omega) (σ 1 (chunks x a i))
    rw [←e,k] at b
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_mul_of_dvd_left d _)).mp b)

#print axioms local_link
end
end SigmaCurlew

/- Uniform frequent hits on a bounded tail where the factor complexity is not superlinear. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaExtension SigmaPlover SigmaWarbler

def Many (K : ℕ) (x : ℕ → ℕ) :=
  ∀ L T : ℕ,∃ m> T,∀ j : ℕ,m≤ j → j≤ L*m → j<(hits x (horizon K*j)).card

def Spread (K : ℕ) (c : ℕ → ℕ) :=
  ∀ R L T : ℕ,∃ m> T,∀ j : ℕ,m≤ j → j≤ L*m →
    ∀ ℓ : ℕ,ℓ.Prime → 5≤ℓ → ℓ≤ R → j<(outliers ℓ c (width R K*j)).card

lemma test (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (y : B^4 < x a) (n : ℕ) :
    Test (chunks x a) n :=
  ⟨fun i _ => (local_link o h y i).1,fun i _ => (local_link o h y i).2.1⟩

theorem many (o : Orbit x) (h : ∀ i,repeats x a i ≤ B)
    (v : ¬Superlinear (repeats x a)) (y : B^4 < x (a+b)) (u : B^2 ≤ 2^K) :
    Many K (fun i => x (a+b+i)) ∧ Spread K (chunks x (a+b)) := by
  have w (i : ℕ) : repeats x (a+b) i ≤ B := by
    simpa only [repeats,Nat.add_assoc] using h (b+i)
  have z := (SigmaStarling.necessary o h v y).2.2.2
  have r := SigmaDunlin.chain o w y u
  have t := test o w y
  constructor
  · intro L T
    obtain ⟨m,g,f⟩ := z (horizon K*L) T
    refine ⟨m,g,fun j e s => frequent (m:=j) (by omega) (r _) (t _)
      (fun i _ => (SigmaPlover.tail o w y i).2.2.1) ?_ ?_ ?_⟩
    · intro i _ p
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
      exact (local_link o w y k).2.2
    · intro i _
      obtain ⟨p,_,_,_,d⟩ := (SigmaPlover.tail o w y i).2.2.2.1
      exact ⟨p,d⟩
    rw [SigmaDunlin.den_eq]
    exact (f _ (by rw [mul_assoc];exact Nat.mul_le_mul_left _ s)).trans
      (Nat.pow_le_pow_right (by decide) e)
  intro R L T
  obtain ⟨m,g,f⟩ := z (width R K*L) T
  refine ⟨m,g,fun j e s ℓ l q i => lower_count (m:=j) l q i (by omega) (r _) (t _) ?_⟩
  rw [SigmaDunlin.den_eq]
  exact (f _ (by rw [mul_assoc];exact Nat.mul_le_mul_left _ s)).trans
    (Nat.pow_le_pow_right (by decide) e)

#print axioms Many
#print axioms Spread
#print axioms test
#print axioms many
end
end SigmaCurlew

/- The obstructions under the original unitary-divisor assumption, with a small-ratio corollary. -/

namespace SigmaCurlew
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}
open SigmaExtension SigmaPlover SigmaWarbler

lemma consequence (o : Orbit x) (h : ∀ i,repeats x a i ≤ B)
    (v : ¬Superlinear (repeats x a)) :
    (∀ b K : ℕ,B^4 < x (a+b) → B^2 ≤ 2^K →
      Many K (fun i => x (a+b+i)) ∧ Spread K (chunks x (a+b))) ∧
    ∀ r : ℕ,∃ i≥ r,Hit (x (a+i)) ∧ 3125≤ repeats x a i := by
  refine ⟨fun b K y u => many o h v y u,?_⟩
  intro r
  let b := B^4+r+1
  have y : B^4 < x (a+b) :=
    lt_of_lt_of_le (by unfold id b;omega) (o.increasing.id_le (a+b))
  obtain ⟨m,g,t⟩ := (many o h v y (Nat.lt_two_pow_self (n:=B^2)).le).1 1 0
  obtain ⟨j,s⟩ := card_pos.mp (g.trans (t m le_rfl (by simp)))
  have w : Hit (x (a+b+j)) := (mem_filter.mp s).2
  refine ⟨b+j,by unfold b;omega,?_⟩
  rw [repeats,←Nat.add_assoc]
  exact ⟨w,w.size (Nat.zero_lt_of_lt (o.pos _))⟩

theorem direct (z : ℕ) (hz : 1 < z)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] z=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] z
    (∃ i,Squarefree (x i)) ∨ (∀ a B : ℕ,(∀ i,repeats x a i ≤ B) →
      Superlinear (repeats x a) ∨
      ((∀ b K : ℕ,B^4 < x (a+b) → B^2 ≤ 2^K →
        Many K (fun i => x (a+b+i)) ∧ Spread K (chunks x (a+b))) ∧
      ∀ r : ℕ,∃ i≥ r,Hit (x (a+i)) ∧ 3125≤ repeats x a i)) := by
  intro x
  by_cases done : ∃ i,Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hz
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  exact Or.inr fun a B p => or_iff_not_imp_left.mpr (consequence o p)

theorem small_ratio (z : ℕ) (hz : 1 < z)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] z=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) (a : ℕ) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] z
    (∀ i,repeats x a i < 3125) → ¬Superlinear (repeats x a) →
    ∃ i,Squarefree (x i) := by
  intro x h v
  rcases direct z hz ok with y|y
  · exact y
  obtain ⟨i,_,_,k⟩ := ((y a 3124 (fun i => Nat.le_of_lt_succ (h i))).resolve_left v).2 0
  exact ((h i).not_ge k).elim

#print axioms consequence
#print axioms direct
#print axioms small_ratio
end
end SigmaCurlew
