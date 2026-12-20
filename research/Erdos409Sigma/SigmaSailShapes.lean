import SigmaSailIdentity

/-! A uniform description of the three factor patterns allowed inside a quiet quintic block. -/

namespace SigmaSail
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (step_formula)
open SigmaHeavy (Balanced Simple Rough Patch)
open SigmaTrio (Distinct Fourth)
open SigmaQuota (degree)
variable {a q r t y c n M H w i j k b d B L : ℕ} {x : ℕ → ℕ}

def Shape (M B n : ℕ) := Rough M n ∧ (Simple n ∨ Balanced M B n)

structure Power (M n a q r y b : ℕ) : Prop where
  double : r=q
  eq : n=a*q^4
  pq : q.Prime
  pa : a.Prime
  cp : q.Coprime a
  large : M< q
  unit : q.Coprime 4
  cap : a*q^4≤ M^8
  py : y.Prime
  high : M< y
  pos : 0< b
  step : b*y^2+1=(a+1)*(q^4+q^3+q^2+q+1)

structure Row (M n t a q r y b : ℕ) : Prop where
  pa : a.Prime
  pq : q.Prime
  pr : r=1 ∨ r.Prime
  input : n=a*(q*r)^2
  output : t=b*y^2
  path : SigmaHarbor.Mixed 8 M n a q r y b ∨ Power M n a q r y b

def Possible (M n t : ℕ) := ∃ a q r y b,Row M n t a q r y b

lemma distinct (s : Chain x) (h : Distinct M B (x i)) (m : 256≤ M)
    (c : 3*x i≤ M^8) (z : B^degree≤ M^(degree+1))
    (o : 0< b) (j : y.Prime) (v : M< y) (t : x (i+1)=b*y^2) :
    Possible M (x i) (x (i+1)) := by
  obtain ⟨a,q,r,pq,p,rp,e,f,g,_,_,_,l,a₁,k,q₁,d,r₁,n⟩ := h
  have u := square pq p rp e f g n s t
  rw [n] at c
  refine ⟨a,q,r,y,b,pq,p,.inr rp,n,t,.inl ⟨n,.inr ⟨?_,?_⟩⟩⟩
  · exact ⟨pq,p,rp,j,⟨e,f,g⟩,v.le,o,⟨l.le,k.le,d.le,(Nat.pow_le_pow_left a₁.le _).trans z,
      (Nat.pow_le_pow_left q₁.le _).trans z,(Nat.pow_le_pow_left r₁.le _).trans z⟩,u.symm⟩
  exact ⟨by omega,m,p,pq,rp,j,o,e.symm,f.symm,g.symm,k,d,v,c,u⟩

#print axioms Shape
#print axioms Power
#print axioms Row
#print axioms Possible
#print axioms distinct
end
end SigmaSail
