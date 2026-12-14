import SigmaQuarticBudgetAll

/-! A small prime missing from an integer. Count products of a square and a divisor to obtain an explicit bound without estimates on the distribution of primes. -/

namespace SigmaShortProgression
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {H : ℕ}
variable {b' : ℤ}

lemma core (v : D≠0) (w : ∀ p : ℕ,p.Prime → p≤ K → p∣D)
    (h : a≤ K) (q : Squarefree a) : a∣D := by
  rw [←Nat.prod_primeFactors_of_squarefree q]
  apply (Nat.prod_primeFactors_dvd_iff v).mpr
  intro p j
  obtain ⟨g,k,l⟩ := Nat.mem_primeFactors.mp j
  exact Nat.mem_primeFactors.mpr ⟨g,w _ g ((Nat.le_of_dvd (Nat.pos_of_ne_zero l) k).trans h),v⟩

lemma cover (v : D≠0) (w : ∀ p : ℕ,p.Prime → p≤ K^2 → p∣D) :
    Icc 1 (K^2)⊆(Icc 1 K ×ˢ D.divisors).image (fun z => z.1^2*z.2) := by
  intro t j
  obtain ⟨h,l⟩ := mem_Icc.mp j
  obtain ⟨a,b,m,n,e,g⟩ := Nat.sq_mul_squarefree_of_pos h
  have i : a≤ K^2 := (Nat.le_of_dvd h (by rw [←e];exact dvd_mul_left _ _ : a∣t)).trans l
  have k : b≤ K :=
    (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
      ((Nat.le_mul_of_pos_right (b^2) m).trans (e.le.trans l))
  exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨mem_Icc.mpr ⟨n,k⟩,
    Nat.mem_divisors.mpr ⟨core v w i g,v⟩⟩,e⟩

theorem small_prime (v : D≠0) :
    ∃ p : ℕ,p.Prime ∧ p≤(D.divisors.card+1)^2 ∧ ¬p∣D := by
  by_contra! w
  have h := (card_le_card (cover v w)).trans card_image_le
  rw [card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_sub_cancel] at h
  nlinarith

#print axioms core
#print axioms cover
#print axioms small_prime
end
end SigmaShortProgression

/-! Every progression with nonzero step encounters a multiple of a small prime, uniformly in the initial value. -/

namespace SigmaShortProgression
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {H : ℕ}
variable {b' : ℤ}

lemma divisible (v : p.Prime) (w : ¬p∣s.natAbs) (x : ℤ) :
    ∃ m : ℕ,m< p ∧ (p:ℤ)∣(x+m*s) := by
  let : Fact p.Prime := ⟨v⟩
  have a : (s:ZMod p)≠0 := by
    intro y
    have d := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp y)
    exact w (by simpa only [Int.natAbs_natCast] using d)
  let u := -(x:ZMod p)/(s:ZMod p)
  refine ⟨u.val,ZMod.val_lt _,(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact (congrArg ((x:ZMod p)+·) (div_mul_cancel₀ _ a)).trans (add_neg_cancel _)

theorem block (x : ℤ) (y : s≠0) :
    ∃ p : ℕ,p.Prime ∧ p≤(s.natAbs.divisors.card+1)^2 ∧
      ∃ m : ℕ,m< p ∧ (p:ℤ)∣(x+m*s) := by
  obtain ⟨p,g,c,l⟩ := small_prime (Int.natAbs_ne_zero.mpr y)
  exact ⟨p,g,c,divisible g l x⟩

theorem cannot (x : ℤ) (y : s≠0) (b : (s.natAbs.divisors.card+1)^2≤ M)
    (h : M≤ N) (v : ∀ m< M,∃ q : ℕ,q.Prime ∧ N< q ∧ x+m*s=q) : False := by
  obtain ⟨p,g,c,m,t,a⟩ := block x y
  obtain ⟨q,u,j,e⟩ := v m (t.trans_le (c.trans b))
  rw [e] at a
  have d : p∣q := by exact_mod_cast a
  have k := (Nat.dvd_prime u).mp d
  have := g.two_le
  omega

#print axioms divisible
#print axioms block
#print axioms cannot
end
end SigmaShortProgression

/-! Polynomially bounded nonzero steps allow fewer than any fixed positive power of the scale consecutive large primes. -/

namespace SigmaShortProgression
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {H : ℕ}
variable {b' : ℤ}

theorem modulus (d k : ℕ) (p : 0< k) :
    ∀ᶠ N : ℕ in atTop,∀ D : ℕ,D≤ N^d → ((D.divisors.card+1)^2)^k≤ N := by
  filter_upwards [SigmaLattice.divisors d (2*(k*2)) (by omega),
    eventually_ge_atTop (2^(2*(k*2)))] with N y l
  intro D v
  let m := max D.divisors.card 1
  have z : m^(2*(k*2))≤ N := by
    unfold m
    rcases le_total 1 D.divisors.card with e|e
    · rw [max_eq_left e]
      exact y _ v
    rw [max_eq_right e,one_pow]
    exact (Nat.one_le_pow _ _ (by decide : 0<(2:ℕ))).trans l
  have b : D.divisors.card+1≤2*m := by unfold m;omega
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [←pow_mul,←pow_mul,sq N]
  refine (Nat.pow_le_pow_left b _).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul l z

theorem subpower (d k : ℕ) (p : 0< k) :
    ∀ᶠ N : ℕ in atTop,∀ x s : ℤ,s≠0 → s.natAbs≤ N^d →
      ∀ M : ℕ,N≤ M^k → ¬∀ m< M,∃ q : ℕ,q.Prime ∧ N< q ∧ x+m*s=q := by
  filter_upwards [modulus d k p] with N y
  intro x s g v M u w
  have b := y _ v
  have h := (Nat.pow_le_pow_iff_left p.ne').mp (b.trans u)
  exact cannot x g le_rfl ((Nat.le_self_pow p.ne' _).trans b)
    (fun m j => w m (j.trans_le h))

#print axioms modulus
#print axioms subpower
end
end SigmaShortProgression
