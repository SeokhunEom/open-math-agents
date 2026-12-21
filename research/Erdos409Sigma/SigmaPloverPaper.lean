import SigmaExtensionAll

/-! A bounded ratio gives a unique bounded square cofactor in a prime-free orbit. -/

/-! Recover the bounded square cofactor using a gcd, including arbitrary prime powers. -/

namespace SigmaPlover
noncomputable section
open Finset SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x : ℕ → ℕ} {i j a p c b B n : ℕ}

def body (n : ℕ) := n.gcd (rootOf n ^ 2)

lemma base (h : n = p*b^2) (d : 0 < n) : b ∣ rootOf n := by
  have q : n ∣ (p*b)^2 := by
    exact ⟨p,by rw [h];ring⟩
  have a := radical_dvd_radical q (by
    intro e
    have t : p*b=0 := by simpa using e
    have y : n=0 := by rw [h,sq,←mul_assoc,t,zero_mul]
    omega)
  rw [radical_pow _ (by decide : 2≠0)] at a
  have u : rad n ∣ p*b := a.trans radical_dvd_self
  rw [rootOf,Nat.dvd_div_iff_mul_dvd (show rad n ∣ n from radical_dvd_self)]
  exact (mul_dvd_mul_right u b).trans (by rw [mul_assoc,h,sq])

lemma positive (h : 0 < n) : 0 < rootOf n :=
  Nat.div_pos (Nat.radical_le_self_iff.mpr h.ne') (Nat.radical_pos n)

lemma recover (e : n=p*b^2) (w : B^4 < n) (k : rootOf n ≤ B) :
    b ≤ B ∧ B^2 < p ∧ b^2 ∣ body n := by
  have r : 0 < n := Nat.zero_lt_of_lt w
  have d := base e r
  have g := (Nat.le_of_dvd (positive r) d).trans k
  refine ⟨g,?_,Nat.dvd_gcd (by rw [e];exact Nat.dvd_mul_left ..) (pow_dvd_pow_of_dvd d 2)⟩
  by_contra! h
  have y := Nat.mul_le_mul h (Nat.pow_le_pow_left g 2)
  rw [← e,←pow_add] at y
  exact w.not_ge y

#print axioms body
#print axioms base
#print axioms positive
#print axioms recover
end
end SigmaPlover

/-! In the bounded-ratio range the unique prime of odd exponent must have exponent one. -/

namespace SigmaPlover
noncomputable section
open Finset SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x : ℕ → ℕ} {i j a p c b B n : ℕ}

lemma expose (d : B^4 < n) (k : rootOf n ≤ B) (a : Allowed n) (a' : Allowed (σ 1 n-1))
    (g : ¬n.Prime) :
    1 < body n ∧ body n ≤ B^2 ∧ IsSquare (body n) ∧
      ∃ p, p.Prime ∧ B^2 < p ∧ (body n).Coprime p ∧ n=body n*p := by
  have h := Nat.zero_lt_of_lt d
  have b : ¬IsSquare n := by
    rintro ⟨q,e⟩
    have r : n=1*q^2 := by rw [one_mul,sq,e]
    obtain ⟨f,l,_⟩ := recover r d k
    have p := positive h
    exact l.not_ge (Nat.one_le_pow _ _ (p.trans_le k))
  obtain ⟨p,e,u,pr,_,_,_,v,_,⟨t,z⟩⟩ := normal_form h.ne' a a' b
  let r := p^t*u
  have y : n=p*r^2 := by
    unfold r
    rw [v,z,pow_succ,pow_mul,mul_pow]
    ring
  obtain ⟨_,l,s⟩ := recover y d k
  have o : 0 < body n := Nat.gcd_pos_of_pos_left _ h
  have w : body n ≤ B^2 := (Nat.gcd_le_right n (pow_pos (positive h) 2)).trans
    (Nat.pow_le_pow_left k 2)
  have q := (Nat.coprime_of_lt_prime o.ne' (w.trans_lt l) pr).symm
  have t₀ : body n ∣ p*r^2 := y ▸ (show body n ∣ n from Nat.gcd_dvd_left _ _)
  have t₁ : body n=r^2 := Nat.dvd_antisymm (q.dvd_of_dvd_mul_left t₀) s
  have m : n=body n*p := by rw [t₁,mul_comm];exact y
  refine ⟨?_,w,⟨r,by rw [t₁,sq]⟩,p,pr,l,q,m⟩
  by_contra! z
  have e := m
  rw [show body n=1 by omega,one_mul] at e
  exact g (e.symm ▸ pr)

#print axioms expose
end
end SigmaPlover

/-! The cofactor is a letterwise function of the ratio, even outside the tail. -/

namespace SigmaPlover
noncomputable section
open Finset SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x : ℕ → ℕ} {i j a p c b B n : ℕ}

def block (t : ℕ) := t*rad t

lemma identify (h : 0 < n) : body n=block (rootOf n) := by
  have p := positive h
  have m : rad (rootOf n) ∣ rad n := radical_dvd_radical
    (Nat.div_dvd_of_dvd (show rad n ∣ n from radical_dvd_self)) h.ne'
  have o : Squarefree ((rad n).gcd (rootOf n)) :=
    Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left ..) UniqueFactorizationMonoid.squarefree_radical
  have u : (rad n).gcd (rootOf n) = rad (rootOf n) :=
    Nat.dvd_antisymm ((UniqueFactorizationMonoid.dvd_radical_iff o.isRadical p.ne').mpr
      (Nat.gcd_dvd_right ..)) (Nat.dvd_gcd m radical_dvd_self)
  have v : rootOf n*rad n=n := Nat.div_mul_cancel (show rad n ∣ n from radical_dvd_self)
  calc
    body n = (rootOf n*rad n).gcd (rootOf n*rootOf n) := by rw [v,←sq];rfl
    _ = block (rootOf n) := by rw [Nat.gcd_mul_left,u];rfl

#print axioms block
#print axioms identify
end
end SigmaPlover

/-! On any sufficiently late bounded-ratio tail these square labels give exact affine equations. -/

namespace SigmaPlover
noncomputable section
open Finset SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x : ℕ → ℕ} {i j a p c b B n : ℕ}

def repeats (x : ℕ → ℕ) (a i : ℕ) := rootOf (x (a+i))

def chunks (x : ℕ → ℕ) (a i : ℕ) := body (x (a+i))

lemma project (o : Orbit x) : chunks x a i=block (repeats x a i) :=
  identify (Nat.zero_lt_of_lt (o.pos _))

theorem tail (o : Orbit x) (h : ∀ i,repeats x a i ≤ B) (d : B^4 < x a) (i : ℕ) :
    1 < chunks x a i ∧ chunks x a i ≤ B^2 ∧ IsSquare (chunks x a i) ∧
      (∃ p,p.Prime ∧ B^2 < p ∧ (chunks x a i).Coprime p ∧ x (a+i)=chunks x a i*p) ∧
      chunks x a i*x (a+(i+1)) = σ 1 (chunks x a i)*x (a+i)+price (chunks x a i) := by
  have u := d.trans_le (o.increasing.monotone (Nat.le_add_right a i))
  obtain ⟨p,v,s,P,pr,w,y,z⟩ := expose u (h i) (o.ok _) (o.next _) (o.no _)
  refine ⟨p,v,s,⟨P,pr,w,y,z⟩,ordinary (Nat.zero_lt_of_lt p) pr y z ?_⟩
  rw [←Nat.add_assoc,o.step]
  have r := sigma_ge (o.pos (a+i))
  omega

#print axioms repeats
#print axioms chunks
#print axioms project
#print axioms tail
end
end SigmaPlover
