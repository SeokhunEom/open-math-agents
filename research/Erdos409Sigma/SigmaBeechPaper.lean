import Mathlib

/-! A pairwise denominator bound loses at most one evaluation on an affine line. -/

/-! A pairwise lcm bound at every prime loses only one sample in the product. -/

namespace SigmaBeech
noncomputable section
open scoped Classical
open Finset
open Real (log)
variable {n D P : ℕ} {s : Fin (n+1) → ℕ} {x y z : ℚ} {A : ℝ}

lemma pairs (h : ∀ i j,i≠j → D≤ P+max (s i) (s j)) :
    n*D≤ n*P+∑ i,s i := by
  obtain ⟨i,t,k⟩ := univ.exists_min_image s univ_nonempty
  have e := sum_le_sum (s:=univ.erase i) (f:=fun _ => D) (g:=fun j => P+s j) (by
    intro j u
    have g := h j i (mem_erase.mp u).1
    rwa [max_eq_left (k j (mem_univ j))] at g)
  rw [sum_add_distrib,sum_const,sum_const,card_erase_of_mem t,card_univ,
    Fintype.card_fin,Nat.add_sub_cancel,smul_eq_mul,smul_eq_mul] at e
  exact e.trans (add_le_add le_rfl (sum_le_sum_of_subset (erase_subset i univ)))

lemma product (d : D≠0) (e : P≠0) (g : ∀ i,s i≠0)
    (h : ∀ i j,i≠j → D∣P*Nat.lcm (s i) (s j)) :
    D^n∣P^n*∏ i,s i := by
  have f : (∏ i,s i)≠0 := prod_ne_zero_iff.mpr fun i _ => g i
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero n d) (mul_ne_zero (pow_ne_zero n e) f)).mp
  intro p
  rw [Nat.factorization_mul (pow_ne_zero n e) f,Nat.factorization_pow,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
    Nat.factorization_prod_apply (fun i _ => g i)]
  apply pairs
  intro i j v
  have u := (Nat.factorization_le_iff_dvd d
    (mul_ne_zero e (Nat.lcm_ne_zero (g i) (g j)))).mpr (h i j v) p
  rw [Nat.factorization_mul e (Nat.lcm_ne_zero (g i) (g j)),Nat.factorization_lcm (g i) (g j),
    Finsupp.add_apply,Finsupp.sup_apply] at u
  exact u

#print axioms pairs
#print axioms product
end
end SigmaBeech

/-! Pairwise control gives an averaged logarithmic denominator estimate. -/

namespace SigmaBeech
noncomputable section
open scoped Classical
open Finset
open Real (log)
variable {n D P : ℕ} {s : Fin (n+1) → ℕ} {x y z : ℚ} {A : ℝ}

lemma logs (d : D≠0) (e : P≠0) (g : ∀ i,s i≠0)
    (h : ∀ i j,i≠j → D∣P*Nat.lcm (s i) (s j))
    (b : ∀ i,log (s i)≤ A) :
    n*log D≤ n*log P+((n:ℝ)+1)*A := by
  have f : (∏ i,s i)≠0 := prod_ne_zero_iff.mpr fun i _ => g i
  have u := Nat.le_of_dvd (show 0< P^n*∏ i,s i by positivity) (product d e g h)
  have c := Real.log_le_log (show (0:ℝ)<↑(D^n) by positivity)
    (show (↑(D^n):ℝ)≤↑(P^n*∏ i,s i) by exact_mod_cast u)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),Nat.cast_pow,
    Nat.cast_pow,Real.log_pow,Real.log_pow,Nat.cast_prod,Real.log_prod
    (fun i _ => Nat.cast_ne_zero.mpr (g i))] at c
  have z := sum_le_sum (s:=univ) (fun i _ => b i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at z
  exact c.trans (add_le_add le_rfl z)

#print axioms logs
end
end SigmaBeech

/-! Any fixed pair of distinct samples clears one common denominator, up to a factorial. -/

namespace SigmaBeech
noncomputable section
open scoped Classical
open Finset
open Real (log)
variable {n D P : ℕ} {s : Fin (n+1) → ℕ} {x y z : ℚ} {A : ℝ}

lemma offset (j : ℕ) (x z : ℚ) : (((j:ℚ)-z)*x).den∣z.den*x.den := by
  apply (Rat.mul_den_dvd ..).trans
  apply mul_dvd_mul_right
  simp

lemma divide {k : ℕ} (d : k≠0) (x : ℚ) : x.den∣k*((k:ℚ)*x).den := by
  have w := Rat.mul_den_dvd (k:ℚ)⁻¹ ((k:ℚ)*x)
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr d)] at w
  simpa [d] using w

def atIndex (x y : ℚ) (i : Fin (n+1)) := x+(i.val:ℚ)*y

lemma joint {v : ℚ} (c : ∀ i j : Fin (n+1),i< j →
    ((↑(j.val-i.val):ℚ)*v).den∣P*Nat.lcm (atIndex x y i).den (atIndex x y j).den)
    (i j : Fin (n+1)) (a : i≠j) :
    v.den∣n.factorial*P*Nat.lcm (atIndex x y i).den (atIndex x y j).den := by
  have s (i j : Fin (n+1)) (p : i< j) :
      v.den∣n.factorial*(P*Nat.lcm (atIndex x y i).den (atIndex x y j).den) := by
    have d := Nat.sub_pos_of_lt (show i.val< j.val from p)
    exact (divide d.ne' v).trans
      (mul_dvd_mul (Nat.dvd_factorial d (by omega)) (c i j p))
  rw [mul_assoc]
  rcases lt_or_gt_of_ne a with r|r
  · exact s i j r
  rw [Nat.lcm_comm]
  exact s j i r

#print axioms offset
#print axioms divide
#print axioms atIndex
#print axioms joint
end
end SigmaBeech

/-! Two samples control both the slope and a rational extrapolation. -/

namespace SigmaBeech
noncomputable section
open scoped Classical
open Finset
open Real (log)
variable {n D P : ℕ} {s : Fin (n+1) → ℕ} {x y z : ℚ} {A : ℝ}

lemma slope (x y : ℚ) (i j : Fin (n+1)) (a : i≠j) :
    y.den∣n.factorial*Nat.lcm (atIndex x y i).den (atIndex x y j).den := by
  rw [←mul_one n.factorial]
  refine joint ?_ i j a
  intro i j p
  rw [one_mul,show (↑(j.val-i.val):ℚ)*y=atIndex x y j-atIndex x y i by
    rw [Nat.cast_sub (show i.val≤ j.val from p.le)]; unfold atIndex; ring,Nat.lcm_comm]
  exact Rat.sub_den_dvd_lcm ..

lemma extrapolate (x y z : ℚ) (i j : Fin (n+1)) (a : i≠j) :
    (x+z*y).den∣n.factorial*z.den*Nat.lcm (atIndex x y i).den (atIndex x y j).den := by
  refine joint ?_ i j a
  intro i j p
  rw [show (↑(j.val-i.val):ℚ)*(x+z*y)=
      (j.val-z)*atIndex x y i-(i.val-z)*atIndex x y j by
    rw [Nat.cast_sub (show i.val≤ j.val from p.le)]; unfold atIndex; ring]
  refine (Rat.sub_den_dvd_lcm ..).trans (Nat.lcm_dvd ?_ ?_)
  · exact (offset ..).trans (mul_dvd_mul_left _ (Nat.dvd_lcm_left _ _))
  exact (offset ..).trans (mul_dvd_mul_left _ (Nat.dvd_lcm_right _ _))

#print axioms slope
#print axioms extrapolate
end
end SigmaBeech

/-! Logarithmic losses for a slope and extrapolation are bounded uniformly in the line. -/

namespace SigmaBeech
noncomputable section
open scoped Classical
open Finset
open Real (log)
variable {n D P : ℕ} {s : Fin (n+1) → ℕ} {x y z : ℚ} {A : ℝ}

lemma line (x y z : ℚ) (b : ∀ i : Fin (n+1),log (atIndex x y i).den≤ A) :
    n*log y.den≤ n*log n.factorial+((n:ℝ)+1)*A ∧
    n*log (x+z*y).den≤ n*(log n.factorial+log z.den)+((n:ℝ)+1)*A := by
  have d := Nat.factorial_ne_zero n
  have r := z.den_ne_zero
  constructor
  · exact logs y.den_ne_zero d (fun i => (atIndex x y i).den_ne_zero) (slope x y) b
  rw [←Real.log_mul (by positivity) (by positivity),←Nat.cast_mul]
  exact logs (x+z*y).den_ne_zero (mul_ne_zero d r) (fun i => (atIndex x y i).den_ne_zero)
    (extrapolate x y z) b

#print axioms line
end
end SigmaBeech
