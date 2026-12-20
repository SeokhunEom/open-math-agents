import SigmaTrioTypes

/-! A balanced row forces a nearby distinct triple or one of the scarce fourth-power starts. -/

namespace SigmaTrio
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}
open SigmaHeavy (Balanced Simple Rough Patch)
open SigmaQuarticMark (Step Start)
variable {q r y t c w : ℕ}

lemma Fourth.enter (s : Chain x) (h : Fourth M B (x i) a t) (m : 3≤ M)
    (r : Rough M (x (i+1))) (e : Simple (x (i+1)) ∨ Balanced M B (x (i+1)))
    (v : Rough M (x (i+2))) (f : Simple (x (i+2)) ∨ Balanced M B (x (i+2)))
    (c : x (i+2)≤ M^7) :
    Distinct M B (x (i+1)) ∨ ∃ b q,Step M a t b q := by
  have z : a%4=1 := by have := h.rem;omega
  have o : Odd t := h.base.odd_of_ne_two (by have := h.high;omega)
  have n := (s.inc.monotone (show i+1≤ i+2 by omega)).trans c
  have w := h.next s
  rcases e with ⟨b,q,p,j,d,_,eq⟩|e
  · have y : M< q := r _ j.one_lt (by
      rw [eq];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _)
    have k : M< b := r _ p.one_lt (by rw [eq];exact dvd_mul_right _ _)
    obtain ⟨u,V,g,l,a',b'⟩ := witness v f
    rw [eq] at n w
    refine .inr ⟨b,q,h.top.pos,h.base.pos,z,o,j,y,p.pos,n,w,
      .inr ⟨p,k,d.symm,u,V,g,l,a',?_,?_⟩⟩
    · rw [←b']
      exact c.trans (Nat.pow_le_pow_right (by omega) (by decide))
    rw [←b',show i+2=i+1+1 from rfl,s.edge,eq,step_formula p j ((Nat.coprime_primes p j).mpr d)]
  rcases divide e with q|⟨b,q,k⟩
  · exact .inl q
  have b' := k.eq.trans (show b*q^4=b*q^2*q^2 by ring)
  rw [b'] at n w
  exact .inr ⟨b*q^2,q,h.top.pos,h.base.pos,z,o,k.base,k.high,
    Nat.mul_pos k.top.pos (pow_pos k.base.pos 2),n,w,.inl (dvd_mul_left _ _)⟩

def Bad (M d n : ℕ) :=
  ∃ p : ℕ × ℕ,Start M d p ∧ n=p.1*p.2^4

lemma charge (s : Chain x) (h : Balanced M B (x i)) (m : 3≤ M)
    (r : Rough M (x (i+1))) (e : Simple (x (i+1)) ∨ Balanced M B (x (i+1)))
    (v : Rough M (x (i+2))) (f : Simple (x (i+2)) ∨ Balanced M B (x (i+2)))
    (c : x (i+2)≤ M^7) (y : B^d≤ M^(d+1)) :
    Distinct M B (x i) ∨ Distinct M B (x (i+1)) ∨ Bad M d (x i) := by
  rcases divide h with z|⟨a,t,p⟩
  · exact .inl z
  right
  refine (p.enter s m r e v f c).imp_right fun w => ?_
  exact ⟨(a,t),⟨(Nat.pow_le_pow_left p.short.le _).trans y,
    (Nat.pow_le_pow_left p.fine.le _).trans y,w⟩,p.eq⟩

#print axioms Fourth.enter
#print axioms charge
end
end SigmaTrio
