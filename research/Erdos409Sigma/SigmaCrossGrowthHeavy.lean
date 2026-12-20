import SigmaCrossHitting

/-! A slow block either reaches a listed state or has two large cofactor primes in succession. -/

namespace SigmaCrossGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size)
open SigmaTrackGrowth (length total disjoint saving)
open SigmaCrossSeries (Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r α β γ : ℕ} {V : Finset ℕ}
variable {d e a' q' : ℕ} {U S : Finset ℕ}

def Hits (α β N M : ℕ) (V : Finset ℕ) :=
  ∀ a q,Good α β N M a q → ∃ j ≤ 4*M+4,a j*q j^2∈V

def Heavy (α β N : ℕ) (x : ℕ → ℕ) (j : ℕ) :=
  ∃ a q a' r : ℕ, x j=a*q^2 ∧ x (j+1)=a'*r^2 ∧
    a.Prime ∧ q.Prime ∧ a'.Prime ∧ r.Prime ∧ a≠q ∧ a'≠r ∧
    a%12=1 ∧ a' % 12=1 ∧ q%3=2 ∧ r%3=2 ∧ N<a ∧ N<q ∧ N<a' ∧ N<r ∧
    N^(2*(β+α)) < (a*a')^β

lemma dichotomy (s : Chain x) (ns : ∀ i,¬Squarefree (x i)) (p : 3 ≤ N)
    (w : Hits α β N M V) (cap : x (b+length M) ≤ N^5)
    (slow : N*(x (b+length M)-x b)< x b) :
    (∃ j < length M,x (b+j)∈V) ∨ ∃ j < length M,Heavy α β N x (b+j) := by
  obtain ⟨a,q,h,k,z⟩ := SigmaSupercubic.short_chain (L:=4*M+4) (b:=b)
    p s.inc s.gt s.edge s.allowed ns cap slow
  by_cases c : ∀ i < 4*M+4,SigmaCross.scope α β N (a i) (a (i+1))
  · obtain ⟨i,a,r⟩ := w a q ⟨⟨h,k⟩,c⟩
    exact .inl ⟨i,by unfold length;omega,by rw [z i a];exact r⟩
  push Not at c
  obtain ⟨i,u,g⟩ := c
  obtain ⟨f,d,e,r,t,y,j,_⟩ := h i u.le
  obtain ⟨f',d',e',r',t',y',j',_⟩ := h (i+1) u
  exact .inr ⟨i,by unfold length;omega,_,_,_,_,z i u.le,by rw [add_assoc];exact z (i+1) u,
    f,d,f',d',e,e',r,r',t,t',y,j,y',j',lt_of_not_ge g⟩

#print axioms dichotomy
end
end SigmaCrossGrowth
