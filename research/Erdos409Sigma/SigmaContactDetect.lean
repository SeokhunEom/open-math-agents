import SigmaContactRank

/-! At a moving zero the leading derivative detects the multiplicity in residue characteristic zero. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}

structure Flow (F : Type) [Field F] [Algebra F K] (D : K →+ K) : Prop where
  scalar : ∀ c : F, ∃ d : F, D (algebraMap F K c) = algebraMap F K d
  prod : ∀ x y, D (x*y) = D x*y + x*D y

variable (f : Flow F D)
include f

lemma Flow.smul (c : F) : ∃ d : F, ∀ z : K, D (c • z) = c • D z + d • z := by
  obtain ⟨d,w⟩ := f.scalar c
  exact ⟨d, fun z => by simp only [Algebra.smul_def, f.prod,w,add_comm]⟩

lemma Flow.unit : D 1 = 0 := by
  have h := f.prod 1 1
  simp only [mul_one,one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma Flow.pow (x : K) (n : ℕ) : D (x^(n+1)) = (n+1:K)*x^n*D x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x (n+1), f.prod, ih, pow_succ, Nat.cast_succ]
    ring

lemma Flow.detect [CharZero R] (u : φ t=0) (v : φ (D t)≠0) (e : φ x≠0) (n : ℕ) :
    φ (D^[n] (x*t^n)) ≠ 0 := by
  induction n generalizing x with
  | zero => simpa
  | succ n ih =>
    have d : D (x*t^(n+1)) = (D x*t + x*(n+1:K)*D t)*t^n := by
      rw [f.prod, f.pow, pow_succ]
      ring
    rw [iterate_succ_apply,d]
    apply ih
    rw [map_add,map_mul,u,mul_zero,zero_add,map_mul,map_mul,map_add,map_natCast,map_one]
    exact mul_ne_zero (mul_ne_zero e (by exact_mod_cast (Nat.succ_ne_zero n))) v

#print axioms Flow.smul
#print axioms Flow.unit
#print axioms Flow.pow
#print axioms Flow.detect
end
end SigmaContact
