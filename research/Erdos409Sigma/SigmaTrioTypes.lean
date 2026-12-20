import SigmaQuarticMarkSparse
import SigmaHeavyOrbit

/-! Distinguish balanced rows with three different primes from a fourth power times a prime. -/

namespace SigmaTrio
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}
open SigmaHeavy (Balanced Simple Rough Patch)
open SigmaQuarticMark (Step Start)
variable {q r y t c w : ℕ}

def Distinct (M B n : ℕ) :=
  ∃ a q r : ℕ,a.Prime ∧ q.Prime ∧ r.Prime ∧ a≠q ∧ a≠r ∧ q≠r ∧
    a%12=1 ∧ q%3=2 ∧ r%3=2 ∧ M< a ∧ a< B ∧ M< q ∧ q< B ∧ M< r ∧ r< B ∧ n=a*(q*r)^2

structure Fourth (M B n a t : ℕ) : Prop where
  base : t.Prime
  top : a.Prime
  diff : a≠t
  rem : a%12=1
  high : M< t
  fine : t< B
  large : M< a
  short : a< B
  eq : n=a*t^4

lemma divide (h : Balanced M B n) : Distinct M B n ∨ ∃ a t,Fourth M B n a t := by
  obtain ⟨a,t,r,p,i,j,f,g,v,o,k,a₁,a₂,t₁,t₂,r₁,r₂,z⟩ := h
  by_cases q : t=r
  · subst r
    exact .inr ⟨a,t,i,p,f,v,t₁,t₂,a₁,a₂,z.trans (by ring)⟩
  exact .inl ⟨a,t,r,p,i,j,f,g,q,v,o,k,a₁,a₂,t₁,t₂,r₁,r₂,z⟩

lemma Fourth.next (s : Chain x) (h : Fourth M B (x i) a t) :
    x (i+1)+1=(a+1)*SigmaFourth.geom t := by
  have v : σ 1 a=a+1 := by
    simpa [sum_range_succ,add_comm] using
      (show σ 1 (a^1) = ∑ j ∈ range (1+1), a^j from sigma_one_apply_prime_pow h.top)
  rw [s.edge,h.eq,isMultiplicative_sigma.map_mul_of_coprime
    (((Nat.coprime_primes h.top h.base).mpr h.diff).pow_right 4),v,sigma_one_apply_prime_pow h.base]
  simp only [sum_range_succ,sum_range_zero,SigmaFourth.geom]
  ring

lemma witness (h : Rough M n) (z : Simple n ∨ Balanced M B n) :
    ∃ b q : ℕ,0< b ∧ q.Prime ∧ M< q ∧ n=b*q^2 := by
  rcases z with ⟨a,q,p,k,_,_,e⟩|⟨a,q,r,p,k,y,_,_,_,_,_,_,_,o,_,_,_,e⟩
  · exact ⟨a,q,p.pos,k,h q k.one_lt (by rw [e];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _),e⟩
  exact ⟨a*r^2,q,Nat.mul_pos p.pos (pow_pos y.pos 2),k,o,e.trans (by ring)⟩

#print axioms divide
#print axioms Fourth.next
#print axioms witness
end
end SigmaTrio
