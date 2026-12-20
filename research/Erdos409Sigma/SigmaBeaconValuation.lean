import SigmaSpinExclude

/-! A valuation that decreases one prime preserves the other primes and all small nonzero rational weights. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}

lemma nat_small (n : ℕ) : v (n:ℂ)≤1 := by
  induction n with
  | zero => rw [Nat.cast_zero,map_zero]; exact zero_le
  | succ k ih =>
    rw [Nat.cast_succ]
    exact v.map_add_le ih (map_one v).le

lemma int_small (n : ℤ) : v (n:ℂ)≤1 := by
  cases n with
  | ofNat n => simpa using nat_small v n
  | negSucc n => rw [Int.cast_negSucc,v.map_neg]; simpa only [Nat.cast_add,Nat.cast_one] using nat_small v (n+1)

lemma preserves (h : v (p:ℂ)<1) {m : ℤ} (k : p.Coprime m.natAbs) :
    v (m:ℂ)=1 := by
  apply (int_small v m).eq_of_not_lt
  intro g
  obtain ⟨b,c,t⟩ := (Int.isCoprime_iff_nat_coprime (a:=(p:ℤ)) (b:=m)).mpr (by simpa using k)
  have a := congrArg (Int.castRingHom ℂ) t
  simp only [map_add,map_mul,Int.coe_castRingHom,Int.cast_natCast,map_one] at a
  have e : v ((b:ℂ)*p)<1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (zero_le) (int_small v b)).trans_lt h
  have f : v ((c:ℂ)*m)<1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (zero_le) (int_small v c)).trans_lt g
  have w := (v.map_add _ _).trans_lt (max_lt e f)
  rw [a,map_one] at w
  exact (lt_irrefl _ w)

lemma other (h : v (p:ℂ)<1) (k : p.Coprime q) : v (q:ℂ)=1 := by
  simpa using preserves v h (m:=(q:ℤ)) (by simpa using k)

#print axioms nat_small
#print axioms int_small
#print axioms preserves
#print axioms other
end
end SigmaBeacon
