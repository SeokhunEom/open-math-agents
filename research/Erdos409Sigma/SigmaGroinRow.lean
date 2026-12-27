import SigmaHarbourAll
import SigmaBasaltAll
import SigmaMooringRank
import SigmaMooringSpace

/-! Complete arithmetic classification of adjacent rough terms up to
the ninth power, retaining a repeated prime of multiplicity four or six
and a four-prime row as separate possibilities. -/

namespace SigmaGroin
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaHeavy (Balanced Simple Rough)
open SigmaOutcrop (Seven SevenAt Sixth)
open SigmaCargo (G)
open SigmaFlint (Mixed)
variable {M X Y a q r s y b i : ℕ} {x : ℕ → ℕ}

def Shape (M n : ℕ) := Rough M n ∧ (Simple n ∨ Balanced M (M^9) n ∨ Seven M n)

lemma witness (p : Shape M Y) : ∃ b y : ℕ,0< b ∧ y.Prime ∧ M< y ∧ Y=b*y^2 := by
  rcases p with ⟨h,t|t|t⟩
  · exact SigmaTrio.witness (B:=M^9) h (.inl t)
  · exact SigmaTrio.witness h (.inr t)
  obtain ⟨a,q,r,s,w⟩ := t
  exact ⟨a*(r*s)^2,q,mul_pos w.pa.pos (pow_pos (mul_pos w.pr.pos w.ps.pos) _),
    w.pq,w.lq,w.eq.trans (by ring)⟩

def Plain (M X Y a q y b : ℕ) :=
  SigmaCargo.Cell 10 M q a 1 y b ∧ X=a*q^2 ∧ Y=b*y^2

structure Quartic (M X Y a q y b : ℕ) : Prop where
  pq : q.Prime
  pa : a.Prime
  cp : q.Coprime a
  large : M< q
  cap : a*q^4≤ M^10
  py : y.Prime
  high : M< y
  pos : 0< b
  step : b*y^2+1=(a+1)*(q^4+q^3+q^2+q+1)
  input : X=a*q^4
  output : Y=b*y^2

structure Triple (M X Y a q r y b : ℕ) : Prop where
  pair : SigmaCargo.Pair 10 M q a r y b
  large : M< a
  ha : a%12=1
  hq : q%3=2
  hr : r%3=2
  input : X=a*(q*r)^2
  output : Y=b*y^2

def Hybrid (M X Y a q r y b : ℕ) :=
  Mixed M X Y a q r y b ∧ a%12=1 ∧ q%3=2 ∧ r%3=2

structure Tetra (M X Y a q r s y b : ℕ) : Prop where
  four : SigmaMooring.Four 10 M a q r s 1 y b
  shape : SevenAt M X a q r s
  output : Y=b*y^2

def Row (M X Y a q r s y b : ℕ) :=
  Plain M X Y a q y b ∨ Quartic M X Y a q y b ∨ Triple M X Y a q r y b ∨
  Sixth M X Y a q y b ∨ Hybrid M X Y a q r y b ∨ Tetra M X Y a q r s y b

def Possible (M X Y : ℕ) := ∃ a q r s y b,Row M X Y a q r s y b

lemma formula (z : SevenAt M X a q r s) (u : q≠r) (v : q≠s) (w : r≠s) :
    σ 1 X=(a+1)*G q*G r*G s := by
  have aa := (Nat.coprime_primes z.pa z.ps).mpr z.as₀
  have bb := (Nat.coprime_primes z.pq z.ps).mpr v
  have cc := (Nat.coprime_primes z.pr z.ps).mpr w
  have d := (aa.mul_left ((bb.mul_left cc).pow_left 2)).pow_right 2
  rw [z.eq,mul_pow (q*r),←mul_assoc,isMultiplicative_sigma.map_mul_of_coprime d,
    SigmaSail.three z.pa z.pq z.pr z.aq z.ar u,sigma_one_apply_prime_pow z.ps]
  simp only [sum_range_succ,sum_range_zero,G]
  ring

lemma hybrid (z : SevenAt M X a q r s) (c : X≤ M^9) (h : Y+1=σ 1 X)
    (o : 0< b) (p : y.Prime) (d : M< y) (t : Y=b*y^2)
    (u : q≠r ∨ r≠s) (v : q=r ∨ q=s ∨ r=s) : Possible M X Y := by
  obtain ⟨f,g,j⟩ := z.distinct u
  have start (q r : ℕ) (pq : q.Prime) (pr : r.Prime) (aq : a≠q) (ar : a≠r)
      (qr : q≠r) (lq : M< q) (lr : M< r) (eq : X=a*q^4*r^2)
      (fq : q%3=2) (fr : r%3=2) : Possible M X Y :=
    ⟨a,q,r,1,y,b,.inr (.inr (.inr (.inr (.inl
      ⟨⟨z.pa,pq,pr,aq,ar,qr,z.la,lq,lr,eq,c,h,p,d.le,o,t⟩,z.ha,fq,fr⟩))))⟩
  rcases v with rfl|rfl|rfl
  · exact start _ _ z.pq z.ps z.aq z.as₀ (u.resolve_left (not_not.mpr rfl))
      z.lq z.ls (z.eq.trans (by ring)) f j
  · exact start _ _ z.pq z.pr z.aq z.ar (by rcases u with u|u;exact u;exact u.symm)
      z.lq z.lr (z.eq.trans (by ring)) f g
  exact start _ _ z.pr z.pq z.ar z.aq (u.resolve_right (not_not.mpr rfl)).symm
    z.lr z.lq (z.eq.trans (by ring)) g f

lemma adjacent (z : Chain x) (m : 256≤ M) (c : x i≤ M^9) (k : x (i+1)≤ M^9)
    (h : Shape M (x i)) (e : Shape M (x (i+1))) :
    Possible M (x i) (x (i+1)) := by
  have v : 3*x i≤ M^10 := by
    rw [show (10:ℕ)=9+1 from rfl,pow_succ']
    exact Nat.mul_le_mul (by omega) c
  have j : x i≤ M^10 := (Nat.le_mul_of_pos_left _ (by decide : 0<3)).trans v
  obtain ⟨b,y,o,p,d,t⟩ := witness e
  rcases h with ⟨r,⟨a,q,g,f,n,_,w⟩|h|h⟩
  · have cp := (Nat.coprime_primes g f).mpr n
    have t₀ := r q f.one_lt (by rw [w];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
    rw [w] at j
    refine ⟨a,q,1,1,y,b,.inl ⟨?_,w,t⟩⟩
    exact ⟨by omega,m,f,g,p,o,n.symm,t₀,d,one_pos,by rwa [one_mul],
      by rw [←t,z.edge,w,SigmaSupercubic.step_formula g f cp,one_mul]⟩
  · rcases SigmaTrio.divide h with u|⟨a,q,u⟩
    · obtain ⟨a,q,r,pa,pq,pr,aq,ar,qr,ha,hq,hr,la,_,lq,_,lr,_,g⟩ := u
      have c₀ := SigmaSail.square pa pq pr aq ar qr g z t
      rw [g] at v
      exact ⟨a,q,r,1,y,b,.inr (.inr (.inl
        ⟨⟨by omega,m,pq,pa,pr,p,o,aq.symm,ar.symm,qr.symm,lq,lr,d,v,c₀⟩,la,ha,hq,hr,g,t⟩))⟩
    rw [u.eq] at j
    exact ⟨a,q,q,1,y,b,.inr (.inl ⟨u.base,u.top,
      (Nat.coprime_primes u.base u.top).mpr u.diff.symm,u.high,j,p,d,o,
      by rw [←t];exact u.next z,u.eq,t⟩)⟩
  obtain ⟨a,q,r,s,w⟩ := h
  by_cases a₀ : q=r ∧ r=s
  · obtain ⟨rfl,rfl⟩ := a₀
    exact ⟨a,q,q,q,y,b,.inr (.inr (.inr (.inl ⟨w,j,z.edge i,p,d.le,o,t⟩)))⟩
  by_cases b₀ : q=r ∨ q=s ∨ r=s
  · exact hybrid w c (z.edge i) o p d t (not_and_or.mp a₀) b₀
  push Not at b₀
  obtain ⟨u,v,f⟩ := b₀
  refine ⟨a,q,r,s,y,b,.inr (.inr (.inr (.inr (.inr ⟨?_,w,t⟩))))⟩
  refine ⟨w.pa,w.pq,w.pr,w.ps,p,one_pos,o,w.aq,w.ar,w.as₀,u,v,f,w.lq,w.lr,w.ls,d,?_,?_⟩
  · rw [←t,show (10:ℕ)=9+1 from rfl,pow_succ']
    have : 2*x (i+1)≤ M*M^9 := Nat.mul_le_mul (by omega) k
    have := z.gt (i+1)
    omega
  rw [←t,z.edge,one_mul,formula w u v f]

#print axioms Shape
#print axioms witness
#print axioms Plain
#print axioms Quartic
#print axioms Triple
#print axioms Hybrid
#print axioms Tetra
#print axioms Row
#print axioms Possible
#print axioms formula
#print axioms hybrid
#print axioms adjacent

end
end SigmaGroin

