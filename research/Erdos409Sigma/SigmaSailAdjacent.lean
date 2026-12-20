import SigmaSailShapes

/-! Every adjacent pair of allowed shapes has a marked transition, including fourth powers before triples. -/

namespace SigmaSail
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (step_formula)
open SigmaHeavy (Balanced Simple Rough Patch)
open SigmaTrio (Distinct Fourth)
open SigmaQuota (degree)
variable {a q r t y c n M H w i j k b d B L : ℕ} {x : ℕ → ℕ}

lemma adjacent (s : Chain x) (m : 256≤ M) (c : x i≤ M^7)
    (z : B^degree≤ M^(degree+1)) (h : Shape M B (x i)) (e : Shape M B (x (i+1))) :
    Possible M (x i) (x (i+1)) := by
  have v : 3*x i≤ M^8 := by
    rw [show (8:ℕ)=7+1 from rfl,pow_succ']
    exact Nat.mul_le_mul (by omega) c
  have j : x i≤ M^8 := (Nat.le_mul_of_pos_left _ (by decide : 0<3)).trans v
  obtain ⟨b,y,o,p,d,t⟩ := SigmaTrio.witness e.1 e.2
  rcases h with ⟨r,⟨a,q,g,k,n,_,f⟩|h⟩
  · have cp := (Nat.coprime_primes g k).mpr n
    have w := r q k.one_lt (by rw [f];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
    rw [f] at j
    refine ⟨a,q,1,y,b,g,k,.inl rfl,by rwa [mul_one],t,.inl ⟨by rwa [mul_one],.inl ⟨rfl,?_⟩⟩⟩
    exact ⟨by omega,m,k,g,p,o,n.symm,w,d,one_pos,by rwa [one_mul],
      by rw [←t,s.edge,f,step_formula g k cp,one_mul]⟩
  rcases SigmaTrio.divide h with u|⟨a,q,u⟩
  · exact distinct s u m v z o p d t
  have g := u.high
  have co : q.Coprime (2^2) :=
    (u.base.coprime_iff_not_dvd.mpr (fun f => (Nat.le_of_dvd (by decide : 0<2) f).not_gt
      (by omega))).pow_right _
  rw [u.eq] at j
  refine ⟨a,q,q,y,b,u.top,u.base,.inr u.base,u.eq.trans (by ring),t,.inr ?_⟩
  exact ⟨rfl,u.eq,u.base,u.top,(Nat.coprime_primes u.base u.top).mpr u.diff.symm,
    g,co,j,p,d,o,by rw [←t];exact u.next s⟩

#print axioms adjacent
end
end SigmaSail
