import SigmaContactProject

/-! The two weights of a monomial after the starting state is held fixed. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}
variable {b c : Cube d}

def left (b : Cube d) := (b.2.1.val:ℤ)-2*b.1.val
def right (b : Cube d) := (b.2.2.val:ℤ)-2*b.1.val
def rate (s : F) (b : Cube d) : F := (left b : F) + (right b : F)*s
def source (a q r : K) := a*(q*r)^2
def adjust (q r : K) (b : Cube d) :=
  q^(2*d+b.2.1.val-2*b.1.val)*r^(2*d+b.2.2.val-2*b.1.val)

lemma measured (f : Flow F D) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r) (b : Cube d) :
    D (powers a q r d b)=rate s b • powers a q r d b := by
  unfold powers
  rw [f.combine (f.combine (f.weight _ _ e _)
    (f.weight _ _ (show D q=(1:F) • q by rwa [one_smul]) _)) (f.weight _ _ h _)]
  congr 1
  unfold rate left right
  push_cast
  ring

lemma lifted (a q r : K) (b : Cube d) :
    powers a q r d b * (q*r)^(2*d) = source a q r ^ b.1.val * adjust q r b := by
  have p : 2*b.1.val≤2*d := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ b.1.isLt)
  unfold powers source adjust
  rw [mul_pow a,←pow_mul,mul_pow,mul_pow,mul_assoc (a^_),mul_assoc (a^_),mul_assoc (a^_)]
  rw [mul_mul_mul_comm (q^(2*b.1.val)),←pow_add,←pow_add,
    Nat.add_sub_of_le (by omega),Nat.add_sub_of_le (by omega)]
  rw [pow_add,pow_add]
  ring

lemma same (u : left b=left c) (v : right b=right c) (q r : K) :
    adjust q r b=adjust q r c := by
  unfold left at u
  unfold right at v
  unfold adjust
  congr 2 <;> omega

lemma different (u : left b=left c) (v : right b=right c) (h : b≠c) :
    b.1.val≠c.1.val := by
  unfold left at u
  unfold right at v
  intro e
  apply h
  exact Prod.ext (Fin.ext e) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

#print axioms measured
#print axioms lifted
#print axioms same
#print axioms different
end
end SigmaContact
