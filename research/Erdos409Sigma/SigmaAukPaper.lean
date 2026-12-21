import SigmaOuzelPaper

/-! Simultaneous divisibility at returns to a prefix, including arbitrarily high powers. -/

/-! Starting a product within the repeated prefix keeps its numerator and denominator unchanged. -/

namespace SigmaAuk
noncomputable section
open Finset Function SigmaExtension SigmaOuzel
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}

lemma pair (e : Match c 0 d i) :
    topCoeff c 0 (d+i)=topCoeff c 0 d*topCoeff c 0 i ∧
    bottom c 0 (d+i)=bottom c 0 d*bottom c 0 i := by
  induction i with
  | zero => simp [topCoeff,bottom]
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (e.mono (by omega))
    have t := e i (by omega)
    rw [zero_add] at t
    rw [←add_assoc]
    simp only [topCoeff,bottom,a,b,zero_add,t,mul_assoc,and_self]

lemma cut (c : ℕ → ℕ) (i d : ℕ) :
    topCoeff c 0 (i+d)=topCoeff c 0 i*topCoeff c i d ∧
    bottom c 0 (i+d)=bottom c 0 i*bottom c i d := by
  induction d with
  | zero => simp [topCoeff,bottom]
  | succ d ih =>
    obtain ⟨a,b⟩ := ih
    rw [←add_assoc]
    simp only [topCoeff,bottom,a,b,zero_add,mul_assoc,and_self]

lemma move (w : Walk c x) (e : Match c 0 d i) :
    num c i d=num c 0 d ∧ den c i d=den c 0 d := by
  obtain ⟨f,g⟩ := pair e
  obtain ⟨a,b⟩ := cut c i d
  rw [Nat.add_comm d i,a,mul_comm (topCoeff c 0 d)] at f
  rw [Nat.add_comm d i,b,mul_comm (bottom c 0 d)] at g
  have u := Nat.eq_of_mul_eq_mul_left (w.top_pos 0 i) f
  have t := Nat.eq_of_mul_eq_mul_left (w.bottom_pos 0 i) g
  simp only [num,den,u,t,and_self]

#print axioms pair
#print axioms cut
#print axioms move
end
end SigmaAuk

/-! A sufficiently long prefix forces all finitely many specified simple primes at each return. -/

namespace SigmaAuk
noncomputable section
open Finset Function SigmaExtension SigmaOuzel
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}

def Simple (x : ℕ → ℕ) (p : ℕ) :=
  p.Prime ∧ ∃ i,(body (x i)).Coprime p ∧ x i=body (x i)*p

def Charges (c : ℕ → ℕ) (z : ℕ) :=
  ∃ l,0 < l ∧ ∀ d,0 < d → Match c 0 d l → z ∣ num c 0 d

lemma simple (o : Orbit x) (r : Returns (fun j => body (x j))) (f : Simple x p) :
    Charges (fun j => body (x j)) p := by
  obtain ⟨g,i,v,f⟩ := f
  have : Fact p.Prime := ⟨g⟩
  obtain ⟨l,a,w⟩ := r.required o v f
  refine ⟨i+l,by omega,fun d m h => ?_⟩
  rw [←(move (r.walk o) (h.mono (by omega : i ≤ i+l))).1]
  apply w d m
  have e := h.drop (d:=i) (l:=l)
  rw [zero_add,Nat.add_comm d i] at e
  exact e

lemma simultaneous (o : Orbit x) (r : Returns (fun j => body (x j)))
    (f : ∀ p ∈ P, Simple x p) :
    Charges (fun j => body (x j)) (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨1,by decide,fun d _ _ => by simp⟩
  | @insert p P hp ih =>
    have a := f p (mem_insert_self ..)
    have b : ∀ q ∈ P, Simple x q := fun q h => f q (mem_insert_of_mem h)
    obtain ⟨l,u,g⟩ := simple o r a
    obtain ⟨m,_,h⟩ := ih b
    have v : p.Coprime (∏ q ∈ P, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q e
      exact (Nat.coprime_primes a.1 (b q e).1).mpr (fun t => hp (t.symm ▸ e))
    rw [prod_insert hp]
    exact ⟨max l m,by omega,fun d w e => v.mul_dvd_of_dvd_of_dvd
      (g d w (e.mono (le_max_left ..))) (h d w (e.mono (le_max_right ..)))⟩

#print axioms Simple
#print axioms Charges
#print axioms simple
#print axioms simultaneous
end
end SigmaAuk

/-! Concatenating returns with the second block copied exactly gives a product formula after cancellation. -/

namespace SigmaAuk
noncomputable section
open Finset Function SigmaExtension SigmaOuzel
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}

lemma ratio (w : Walk c x) (e : Match c 0 r d) :
    num c 0 (r+d)*(den c 0 r*den c 0 d)=den c 0 (r+d)*(num c 0 r*num c 0 d) := by
  obtain ⟨u,v⟩ := pair e
  apply Nat.eq_of_mul_eq_mul_right (w.bottom_pos 0 (r+d))
  calc
    _ = num c 0 (r+d)*bottom c 0 (r+d)*(den c 0 r*den c 0 d) := by ring
    _ = den c 0 (r+d)*(topCoeff c 0 r*topCoeff c 0 d)*(den c 0 r*den c 0 d) := by
      rw [(w.reduce 0 (r+d)).2.2,u]
    _ = den c 0 (r+d)*(den c 0 r*topCoeff c 0 r)*(den c 0 d*topCoeff c 0 d) := by ring
    _ = _ := by
      rw [←(w.reduce 0 r).2.2,←(w.reduce 0 d).2.2,v]
      ring

lemma stack (w : Walk c x) (e : Match c 0 r d)
    (a : z ∣ num c 0 r) (b : z^(k+1) ∣ num c 0 d) :
    z^(k+1+1) ∣ num c 0 (r+d) := by
  have s := Nat.Coprime.of_dvd_left a (w.reduce 0 r).1
  have t := Nat.Coprime.of_dvd_left ((dvd_pow_self z (Nat.succ_ne_zero k)).trans b)
    (w.reduce 0 d).1
  apply ((s.mul_right t).pow_left (k+1+1)).dvd_of_dvd_mul_right
  rw [ratio w e,pow_succ',mul_comm (den c 0 (r+d))]
  exact dvd_mul_of_dvd_left (mul_dvd_mul a b) _

#print axioms ratio
#print axioms stack
end
end SigmaAuk

/-! At arbitrarily late returns to an arbitrary prefix the reduced numerator is divisible by any prescribed power. -/

namespace SigmaAuk
noncomputable section
open Finset Function SigmaExtension SigmaOuzel
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}

theorem Charges.powers (h : Charges c z) (w : Walk c x) (r : Returns c) (k l m : ℕ) :
    ∃ d,m ≤ d ∧ Match c 0 d l ∧ z^(k+1) ∣ num c 0 d := by
  obtain ⟨L,_,s⟩ := h
  induction k with
  | zero =>
    obtain ⟨d,u,f⟩ := r.late 0 (max L l) (m+1)
    rw [pow_one]
    exact ⟨d,by omega,f.mono (le_max_right ..),s d (by omega) (f.mono (le_max_left ..))⟩
  | succ k ih =>
    obtain ⟨d,u,e,b⟩ := ih
    obtain ⟨a,v,f⟩ := r.late 0 (max L (d+l)) 1
    have t := (f.mono (le_max_right ..)).drop (d:=d) (l:=l)
    rw [zero_add] at t
    exact ⟨a+d,by omega,e.trans t,stack w (f.mono (by omega))
      (s a v (f.mono (le_max_left ..))) b⟩

theorem all_powers (o : Orbit x) (r : Returns (fun j => body (x j)))
    (f : ∀ p ∈ P, Simple x p) (k l m : ℕ) :
    ∃ d,m ≤ d ∧ Match (fun j => body (x j)) 0 d l ∧
      (∏ p ∈ P, p)^k ∣ num (fun j => body (x j)) 0 d := by
  obtain ⟨d,v,e,t⟩ := (simultaneous o r f).powers (r.walk o) r k l m
  exact ⟨d,v,e,(pow_dvd_pow _ (Nat.le_succ k)).trans t⟩

#print axioms Charges.powers
#print axioms all_powers
end
end SigmaAuk
