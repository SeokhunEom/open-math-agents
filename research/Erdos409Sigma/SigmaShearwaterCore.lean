import SigmaOarPaper

/-! Two-step return of the state modulo 432 on prime quartic paths. -/

/- The regular branch forces the sum of the ordinate and the base to vanish modulo nine. -/

namespace SigmaShearwater
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
open SigmaTern
open SigmaTurning (Record Run Walk total Frame)
attribute [local instance] SigmaTern.three
variable {P Q R : ℚ[X]} {x y z m w n t u v : ℚ}
variable {q r s a b c : ℤ} {i j k N : ℕ}
variable {F : ℕ → ℚ[X]} {G : ℕ → ℚ} {B A : ℕ → ℤ}
variable {Z : ℕ → Frame} {W U T : ℕ → ℕ}

lemma ordinate (e : Step P Q x y z m w) (f : Step Q R y u v n t)
    (h : E 3 m 1) (l : E 3 n 1) : E 9 (z+x) 0 := by
  obtain ⟨i,j⟩ := normal (e.forward h)
  obtain ⟨b,b₀,b₁⟩ := (plus_pair e f h l).1.out
  obtain ⟨d,d₀,d₁⟩ := i.out
  obtain ⟨g,g₀,g₁⟩ := j.out
  have f₀ := e.left.int Int3.one.neg
  have f₁ := (e.forward h).int Int3.zero
  rw [show z=P.coeff 2*(x-w)^2-Hc w*(x-w)+S w-1 by linarith [e.eval],b₁,d₁,g₁]
  reduce_three

lemma positive (e : Step P Q q r a m w) (f : Step Q R r s b n t)
    (h : E 3 m 1) (l : E 3 n 1) : 9∣a+q :=
  nine_dvd (by rw [Int.cast_add];exact ordinate e f h l)

lemma reflected (e : E 9 r (-2-(q:ℚ))) : 9∣q+r+2 :=
  nine_dvd (by push_cast;unfold E at e ⊢;convert e using 2;ring)

#print axioms ordinate
#print axioms positive
#print axioms reflected
end
end SigmaShearwater

/- Exact identities for the two successive increments, allowing either branch at the first row. -/

namespace SigmaShearwater
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
open SigmaTern
open SigmaTurning (Record Run Walk total Frame)
attribute [local instance] SigmaTern.three
variable {P Q R : ℚ[X]} {x y z m w n t u v : ℚ}
variable {q r s a b c : ℤ} {i j k N : ℕ}
variable {F : ℕ → ℚ[X]} {G : ℕ → ℚ} {B A : ℕ → ℤ}
variable {Z : ℕ → Frame} {W U T : ℕ → ℕ}

def Moves (q a r b : ℤ) := b*r^2+1=(a+1)*(q^2+q+1)

lemma step (e : Moves q a r b) : b*r^2-a*q^2=(q+1)*(a+q) := by
  unfold Moves at e
  linarith

lemma shift (h : q%3=2) (l : a%3=1) : 9∣a*q^2-1-(a+q) := by
  have p : 3∣q+1 := by omega
  have t : 3∣a*(q-1)-1 := by
    obtain ⟨x,f⟩ : 3∣a-1 := by omega
    obtain ⟨y,g⟩ := p
    exact ⟨y+x*(q-1)-1,by linear_combination (q-1)*f+g⟩
  rw [show a*q^2-1-(a+q)=(q+1)*(a*(q-1)-1) by ring]
  exact mul_dvd_mul p t

lemma equal (h : q%3=2) (l : a%3=1) (j : r%3=2) (m : b%3=1)
    (e : Moves q a r b) : 9∣b+r-(a+q) := by
  have z : 9∣b*r^2-a*q^2 := by
    rw [step e]
    exact mul_dvd_mul (show 3∣q+1 by omega) (show 3∣a+q by omega)
  have u := shift h l
  have v := shift j m
  omega

theorem reflect (h : q%3=2) (l : a%3=1) (j : r%3=2) (m : b%3=1)
    (e : Moves q a r b) (f : Moves r b s c) (p : (9∣a+q) ∨ (9∣q+r+2)) :
    27∣c*s^2-a*q^2 := by
  have z : 27∣(r+1)*(b+r-(a+q)) :=
    mul_dvd_mul (show 3∣r+1 by omega) (equal h l j m e)
  have d : 27∣(q+r+2)*(a+q) := by
    rcases p with t|t
    · exact mul_dvd_mul (show 3∣q+r+2 by omega) t
    exact mul_dvd_mul t (show 3∣a+q by omega)
  rw [show c*s^2-a*q^2=(r+1)*(b+r-(a+q))+(q+r+2)*(a+q) by
    linear_combination step f + step e]
  exact dvd_add z d

#print axioms step
#print axioms shift
#print axioms equal
#print axioms reflect
end
end SigmaShearwater

/- One sign on the full interior of a quartic chain fixes how it advances modulo nine. -/

namespace SigmaShearwater
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
open SigmaTern
open SigmaTurning (Record Run Walk total Frame)
attribute [local instance] SigmaTern.three
variable {P Q R : ℚ[X]} {x y z m w n t u v : ℚ}
variable {q r s a b c : ℤ} {i j k N : ℕ}
variable {F : ℕ → ℚ[X]} {G : ℕ → ℚ} {B A : ℕ → ℤ}
variable {Z : ℕ → Frame} {W U T : ℕ → ℕ}

theorem choices (g : Chain k F B A G) (p : ∀ i≤ k,B i%3=2) (l : ∀ i< k,A i%3=1) :
    (∀ i,0< i → i+2< k → 9∣A i+B i) ∨
    (∀ i,0< i → i+4< k → 9∣B i+B (i+1)+2) := by
  have H := path g p l
  rcases H.signs with s|s
  · left
    intro i j h
    obtain ⟨w,e⟩ := SigmaTern.step (g i (by omega)).map (p i (by omega))
      (p (i+1) (by omega)) (l i (by omega))
    obtain ⟨t,f⟩ := SigmaTern.step (g (i+1) (by omega)).map (p (i+1) (by omega))
      (p (i+2) (by omega)) (l (i+1) (by omega))
    exact positive e f (s _ j (by omega)) (s _ (by omega) h)
  right
  intro i j h
  obtain ⟨_,_,a⟩ := H i (by omega)
  obtain ⟨_,_,b⟩ := H (i+1) (by omega)
  obtain ⟨_,_,c⟩ := H (i+2) (by omega)
  obtain ⟨_,_,d⟩ := H (i+3) (by omega)
  have u := s i j (by omega)
  have v := s (i+1) (by omega) (by omega)
  have w := s (i+2) (by omega) (by omega)
  have y := s (i+3) (by omega) h
  exact reflected (minus_pair a u (minus_contact a b u v).2
    (minus_lead a b c u v w) (minus_lead b c d v w y))

theorem chain (g : Chain k F B A G) (p : ∀ i≤ k,B i%3=2) (l : ∀ i< k,A i%3=1)
    (r : ∀ i< k,Moves (B i) (A i) (B (i+1)) (A (i+1)))
    (j : 0< i) (h : i+4< k) :
    27∣A (i+2)*B (i+2)^2-A i*B i^2 := by
  apply reflect (p _ (by omega)) (l _ (by omega)) (p (i+1) (by omega)) (l _ (by omega))
    (r i (by omega)) (r (i+1) (by omega))
  rcases choices g p l with s|s
  · exact Or.inl (s i j (by omega))
  exact Or.inr (s i j h)

#print axioms choices
#print axioms chain
end
end SigmaShearwater

/- The second iterate returns to the initial state modulo sixteen whenever the two odd bases agree modulo four. -/

namespace SigmaShearwater
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
open SigmaTern
open SigmaTurning (Record Run Walk total Frame)
attribute [local instance] SigmaTern.three
variable {P Q R : ℚ[X]} {x y z m w n t u v : ℚ}
variable {q r s a b c : ℤ} {i j k N : ℕ}
variable {F : ℕ → ℚ[X]} {G : ℕ → ℚ} {B A : ℕ → ℤ}
variable {Z : ℕ → Frame} {W U T : ℕ → ℕ}

lemma cube (p : Odd q) : 8∣q^2-1 := by
  obtain ⟨i,e⟩ := p
  rw [show q^2-1=(q-1)*(q+1) by ring]
  rcases (show 4∣q-1 ∨ 4∣q+1 by omega) with h|h
  · exact mul_dvd_mul h (show 2∣q+1 by omega)
  exact mul_dvd_mul (show 2∣q-1 by omega) h

lemma two (p : Odd q) (t : q%4=r%4) (l : a%4=1) (m : b%4=1)
    (e : Moves q a r b) (f : Moves r b s c) : 16∣c*s^2-a*q^2 := by
  obtain ⟨x,h⟩ := p
  have p' : Odd r := ⟨r/2,by omega⟩
  have d : 16∣(r-q)*(b+r+q+1) :=
    mul_dvd_mul (show 4∣r-q by omega) (show 4∣b+r+q+1 by omega)
  have z : 16∣(q+1)*((q+3)*(a+q)) := by
    rw [←mul_assoc,show (q+1)*(q+3)=(q+2)^2-1 by ring]
    exact mul_dvd_mul (cube ⟨x+1,by omega⟩) (show 2∣a+q by omega)
  have g : 16∣(q+1)*(a*(q^2-1)-b*(r^2-1)) :=
    mul_dvd_mul (show 2∣q+1 by omega)
      (dvd_sub (dvd_mul_of_dvd_right (cube ⟨x,h⟩) _) (dvd_mul_of_dvd_right (cube p') _))
  rw [show c*s^2-a*q^2=(r-q)*(b+r+q+1)+(q+1)*((q+3)*(a+q))+
        (q+1)*(a*(q^2-1)-b*(r^2-1)) by
        linear_combination (q+2)*step e + step f]
  exact dvd_add (dvd_add d z) g

#print axioms cube
#print axioms two
end
end SigmaShearwater

/- A two-step congruence modulo 432 for the states of a quartic prime walk. -/

namespace SigmaShearwater
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
open SigmaTern
open SigmaTurning (Record Run Walk total Frame)
attribute [local instance] SigmaTern.three
variable {P Q R : ℚ[X]} {x y z m w n t u v : ℚ}
variable {q r s a b c : ℤ} {i j k N : ℕ}
variable {F : ℕ → ℚ[X]} {G : ℕ → ℚ} {B A : ℕ → ℤ}
variable {Z : ℕ → Frame} {W U T : ℕ → ℕ}

theorem return432 (g : Chain k F B A G) (p : ∀ i≤ k,B i%3=2) (l : ∀ i< k,A i%3=1)
    (r : ∀ i< k,Moves (B i) (A i) (B (i+1)) (A (i+1)))
    (j : 0< i) (h : i+4< k) :
    432∣A (i+2)*B (i+2)^2-A i*B i^2 := by
  have t := two (g i (by omega)).left (g.step j (by omega))
    (g i (by omega)).residue (g (i+1) (by omega)).residue
    (r i (by omega)) (r (i+1) (by omega))
  have f := chain g p l r j h
  exact (show IsCoprime (16:ℤ) 27 by norm_num).mul_dvd t f

theorem quartic (n : 2≤ N) (w : Walk Z T k) (d : total (Z 0)=4)
    (r : Run N k U W) (y : ∀ i≤ k,Record (Z i) (T i) (U i) (W i))
    (p : ∀ i≤ k,U i%3=2) (c : ∀ i< k,W i%12=1)
    (j : 0< i) (h : i+4< k) : W (i+2)*U (i+2)^2%432=W i*U i^2%432 := by
  obtain ⟨G,g⟩ := SigmaDyadic.prime_chain n w d r y (fun i t => by have := c i t;omega)
  have e (i) (t : i< k) : Moves (U i) (W i) (U (i+1)) (W (i+1)) := by
    unfold Moves
    exact_mod_cast r.step i t
  have a := return432 g (fun i t => by have := p i t;omega)
    (fun i t => by have := c i t;omega) e j h
  have b : (432:ℤ)∣((W (i+2)*U (i+2)^2:ℕ):ℤ)-((W i*U i^2:ℕ):ℤ) := by
    push_cast
    exact a
  omega

#print axioms return432
#print axioms quartic
end
end SigmaShearwater

/- Both primes and the state return to their respective residue classes after two steps. -/

namespace SigmaShearwater
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
open SigmaTern
open SigmaTurning (Record Run Walk total Frame)
attribute [local instance] SigmaTern.three
variable {P Q R : ℚ[X]} {x y z m w n t u v : ℚ}
variable {q r s a b c : ℤ} {i j k N : ℕ}
variable {F : ℕ → ℚ[X]} {G : ℕ → ℚ} {B A : ℕ → ℤ}
variable {Z : ℕ → Frame} {W U T : ℕ → ℕ}

lemma cancel {q r a b : ℕ} (l : Odd q) (p : q%3=2) (v : q%36=r%36)
    (s : a*q^2%432=b*r^2%432) : a%72=b%72 := by
  have e : q^2 ≡ r^2 [MOD 72] := by
    apply Nat.modEq_of_dvd
    have d := (show q ≡ r [MOD 36] from v).dvd
    obtain ⟨t,u⟩ := l
    push_cast at d ⊢
    rw [show (r:ℤ)^2-q^2=(r-q)*(r+q) by ring]
    exact mul_dvd_mul d (show 2∣(r:ℤ)+q by omega)
  have b₂ : Nat.Coprime 2 q := Nat.coprime_two_left.mpr l
  have b₃ : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have k : Nat.Coprime 72 q := (b₂.pow_left 3).mul_left (b₃.pow_left 2)
  have t : a*q^2 ≡ b*r^2 [MOD 432] := s
  exact Nat.ModEq.cancel_right_of_coprime (k.pow_right 2).gcd_eq_one
    ((t.of_dvd (by decide : 72∣432)).trans (e.symm.mul_left b))

def Returns (U W : ℕ → ℕ) (i : ℕ) :=
  U (i+2)%36=U i%36 ∧ W (i+2)%72=W i%72 ∧
    W (i+2)*U (i+2)^2%432=W i*U i^2%432

theorem rows (n : 2≤ N) (w : Walk Z T k) (d : total (Z 0)=4)
    (r : Run N k U W) (y : ∀ i≤ k,Record (Z i) (T i) (U i) (W i))
    (p : ∀ i≤ k,U i%3=2) (c : ∀ i< k,W i%12=1)
    (j : 0< i) (h : i+5< k) : Returns U W i := by
  have u := bases n w d r y p c j h
  have z := quartic n w d r y p c j (by omega)
  have t := r.row (i+2) (by omega)
  exact ⟨u,cancel (t.primeQ.odd_of_ne_two (by have := t.lowQ;omega)) (p _ (by omega)) u z,z⟩

#print axioms cancel
#print axioms rows
end
end SigmaShearwater
