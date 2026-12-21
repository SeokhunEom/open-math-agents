import SigmaAxleAll

/-! A uniform exponent for the size of a partner prime in a long constant run. -/

/- Remove the root at one from the eighth-power support and count the factor q+1 just once. -/

namespace SigmaWhimbrel
noncomputable section
open SigmaSpoke (Covers delta tri regular tri_eval)
open SigmaSpoke.Lift (PowerBound packet_power power_bound loose)
open SigmaAxle (lead root ceiling Fit quad root_pos unequal)
open scoped Classical
variable {p q r m n k d K X Y A B : ℕ}

def support (q : ℕ) := (q+1)*(q^2+1)*(q^4+1)

lemma branch {F : Type} [Field F] {x y : F}
    (u : x^8=1) (j : y=x^3) (w : (x^2+x+1)*(y^2+y+1)=x^2*y^2) :
    (x+1)*(x^2+1)*(x^4+1)=0 := by
  have h : (x-1)*((x+1)*(x^2+1)*(x^4+1))=0 := by linear_combination u
  rcases mul_eq_zero.mp h with e | e
  · rw [sub_eq_zero.mp e] at j w ⊢
    rw [j] at w
    linear_combination w
  exact e

lemma factors (h : regular q r) : Covers (lead q*delta q r) (2*support q) := by
  intro p pr t
  rcases pr.dvd_mul.mp t with a | a
  · unfold lead at a
    rcases pr.dvd_mul.mp a with e | e
    · have l : p∣2 := pr.dvd_of_dvd_pow (n:=2) (by norm_num;exact e)
      exact dvd_mul_of_dvd_left l _
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _) _
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨y,x⟩ := SigmaSpoke.turn h pr a
  have b := congrArg (Nat.cast : ℕ → ZMod p) (tri_eval q r)
  rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr a,zero_add] at b
  unfold tri at b
  push_cast at b
  apply dvd_mul_of_dvd_right _ 2
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  unfold support
  push_cast
  apply branch _ _ b.symm
  · exact_mod_cast ((ZMod.natCast_eq_natCast_iff ..).mpr x)
  · exact_mod_cast ((ZMod.natCast_eq_natCast_iff ..).mpr y)

#print axioms support
#print axioms branch
#print axioms factors
end
end SigmaWhimbrel

/- Keep the adjustable exponent in the support estimate for a difference from a square. -/

namespace SigmaWhimbrel
noncomputable section
open SigmaSpoke (Covers delta tri regular tri_eval)
open SigmaSpoke.Lift (PowerBound packet_power power_bound loose)
open SigmaAxle (lead root ceiling Fit quad root_pos unequal)
open scoped Classical
variable {p q r m n k d K X Y A B : ℕ}

theorem square (h : PowerBound (d+1) K) (x : 0< X) (y : 0< Y)
    (a : 0< A) (s : Covers Y A) (g : X^2≠Y) (u : X^2 ≤ Y+B) (v : Y ≤ X^2+B) :
    X^d ≤ K*(A*B)^(d+2) := by
  have z : Covers (X^2) X := fun _ pr w => pr.dvd_of_dvd_pow w
  have p : (X^2)^(d+1) ≤ K*(X*A*B)^(d+2) := by
    rcases lt_or_gt_of_ne g with t|t
    · have b := packet_power h (loose s z a x (pow_pos x _) t)
      rw [mul_comm A X] at b
      exact (Nat.pow_le_pow_left t.le _).trans (b.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)))
    have b := packet_power h (loose z s x a y t)
    exact b.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _))
  apply le_of_mul_le_mul_right _ (pow_pos x (d+2))
  rw [←pow_add,show d+(d+2)=2*(d+1) by omega,pow_mul]
  exact p.trans_eq (by rw [mul_assoc X,mul_pow X];ring)

lemma factor_bound (u : 1< q) : 2*support q ≤ 16*q^7 := by
  have x (p : ℕ) : q^p+1≤2*q^p := by have := one_le_pow₀ u.le (n:=p); omega
  calc
    _ ≤ 2*((2*q)*(2*q^2)*(2*q^4)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (x 2)) (x 4))
    _ = _ := by ring

lemma window (u : 1< q) : ceiling q ≤ 33*q^4 := by
  have h : q≤ q^2 := Nat.le_self_pow (by decide) _
  have r : tri q ≤ 3*q^2 := by unfold tri; omega
  have j : lead q ≤ 8*q^2 := by unfold lead; omega
  exact (Nat.add_le_add (Nat.pow_le_pow_left r 2) (Nat.mul_le_mul j r)).trans_eq (by ring)

#print axioms square
#print axioms factor_bound
#print axioms window
end
end SigmaWhimbrel

/- The larger prime in a long two-square block is at most a constant times any power above ten of the smaller. -/

namespace SigmaWhimbrel
noncomputable section
open SigmaSpoke (Covers delta tri regular tri_eval)
open SigmaSpoke.Lift (PowerBound packet_power power_bound loose)
open SigmaAxle (lead root ceiling Fit quad root_pos unequal)
open scoped Classical
variable {p q r m n k d K X Y A B : ℕ}

def cap (k K : ℕ) := K*528^(22*k+2)+1

lemma estimate (a : 1< q) (h : regular q r) (s : PowerBound (22*k+1) K) :
    (q*r)^(22*k) ≤ cap k K * (q^11)^(22*k+2) := by
  have b := quad q r
  have p : 0< lead q := by unfold lead; positivity
  have d : 0<2*support q := by unfold support;positivity
  have u : 2*support q*ceiling q ≤ 528*q^11 :=
    (Nat.mul_le_mul (factor_bound a) (window a)).trans_eq (by ring)
  have j := square s (root_pos q r) (mul_pos p (SigmaAxle.dif_pos q r)) d
    (factors h) (unequal a r)
    (B:=ceiling q) (by unfold ceiling;omega) (by unfold ceiling;omega)
  have l : q*r ≤ root q r := by unfold root;nlinarith
  refine (Nat.pow_le_pow_left l _).trans (j.trans ?_)
  apply (Nat.mul_le_mul_left K (Nat.pow_le_pow_left u _)).trans
  rw [mul_pow,←mul_assoc K]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

lemma convert (a : 1< q) (p : 0< A)
    (h : (q*r)^(22*k) ≤ A * (q^11)^(22*k+2)) : r^k ≤ A*q^(10*k+1) := by
  apply le_of_pow_le_pow_left₀ (n:=22) (by decide) (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.zero_lt_of_lt a) (22*k))
  rw [←pow_mul, mul_comm k,←mul_pow]
  apply h.trans
  rw [mul_pow,←pow_mul,←pow_mul,mul_left_comm (q^_) (A^_),←pow_add,
    show 11*(22*k+2)=22*k+(10*k+1)*22 by omega]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)

theorem uniform (k : ℕ) : ∃ C : ℕ,0< C ∧ ∀ q r : ℕ,1< q → regular q r →
    r^k ≤ C*q^(10*k+1) := by
  obtain ⟨K,s⟩ := power_bound (Nat.succ_pos (22*k))
  exact ⟨cap k K,Nat.succ_pos _,fun _ _ a h =>
    convert a (Nat.succ_pos _) (estimate a h s)⟩

#print axioms cap
#print axioms estimate
#print axioms convert
#print axioms uniform
end
end SigmaWhimbrel

/- Quantitative balance between the two primes on every sufficiently long constant run. -/

namespace SigmaWhimbrel
noncomputable section
open SigmaSpoke (Covers delta tri regular tri_eval)
open SigmaSpoke.Lift (PowerBound packet_power power_bound loose)
open SigmaAxle (lead root ceiling Fit quad root_pos unequal)
open scoped Classical
variable {p q r m n k d K A B : ℕ}
open Finset ArithmeticFunction SigmaExtension
open scoped ArithmeticFunction.sigma
open SigmaPlover (body)

def RunBound (d C : ℕ) (X : ℕ → ℕ) : Prop :=
  ∀ i k q r : ℕ, q.Prime → r.Prime → q ≠ r →
    (∀ j < k, body (X (i+j))=q^2*r^2) → 2*(σ 1 (q^2*r^2)-q^2*r^2) ≤ k →
    r^d ≤ C*q^(10*d+1) ∧ q^d ≤ C*r^(10*d+1)

theorem direct (d : ℕ) : ∃ C : ℕ, 0< C ∧
    ∀ n : ℕ, 1 < n → (∀ i a b : ℕ, (fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
    let X := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i, Squarefree (X i)) ∨ RunBound d C X := by
  obtain ⟨C,j,u⟩ := uniform d
  refine ⟨C,j,?_⟩
  intro n hn ok X
  by_cases done : ∃ i, Squarefree (X i)
  · exact Or.inl done
  have step (i : ℕ) : X (i+1)=σ 1 (X i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < X i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit X := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  right
  intro i k q r a b c l s
  rw [SigmaSpoke.sigma_eval a b c] at s
  have w : Fit q r := ⟨a.one_lt,b.one_lt,c,SigmaSpoke.regular_of_run o l a b c s⟩
  exact ⟨u q r a.one_lt w.support,u r q b.one_lt (SigmaAxle.symmetry w).support⟩

#print axioms RunBound
#print axioms direct
end
end SigmaWhimbrel
