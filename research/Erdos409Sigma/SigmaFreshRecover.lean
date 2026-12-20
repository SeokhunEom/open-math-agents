import SigmaGapsScale

/-! Choose the prime coordinates of a state canonically across all windows. -/

namespace SigmaFresh
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}
open SigmaGaps (cut)
open SigmaRewind (Series)
open SigmaVojta.Orbit (Chain)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {X₀ A Q : ℕ → ℕ → ℕ} {a₁ q₁ x x' : ℕ}

def Shape (x a q : ℕ) :=
  a.Prime ∧ q.Prime ∧ a%12=1 ∧ q%3=2 ∧ x=a*q^2

lemma only {b r : ℕ} (s : Shape x a₁ q₁) (t : Shape x b r) : (a₁,q₁)=(b,r) := by
  obtain ⟨u,v,g,h,e⟩ := s
  obtain ⟨w,y,i,j,z⟩ := t
  have d : a₁∣b*r^2 := by rw [←z,e];exact dvd_mul_right _ _
  have m : a₁=b := by
    rcases u.dvd_mul.mp d with p|p
    · exact (Nat.prime_dvd_prime_iff_eq u w).mp p
    have c := (Nat.prime_dvd_prime_iff_eq u y).mp (u.dvd_of_dvd_pow p)
    omega
  subst b
  have r := Nat.eq_of_mul_eq_mul_left u.pos (e.symm.trans z)
  exact Prod.ext rfl ((Nat.pow_left_inj (by decide : 2≠0)).mp r)

def factors (x : ℕ) : ℕ × ℕ :=
  if t : ∃ c : ℕ × ℕ,Shape x c.1 c.2 then t.choose else (0,0)

lemma recover (s : Shape x a₁ q₁) : factors x=(a₁,q₁) := by
  have t : ∃ c : ℕ × ℕ,Shape x c.1 c.2 := ⟨(a₁,q₁),s⟩
  rw [factors,dite_eq_left t]
  exact only t.choose_spec s

#print axioms only
#print axioms recover
end
end SigmaFresh
