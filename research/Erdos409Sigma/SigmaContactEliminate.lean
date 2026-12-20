import SigmaContactStripSize

/-! After clearing one common denominator the entire box maps to bidegree at most three times its side. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

lemma cancelled (m : (A+1)*z=1) (e : i≤ d) :
    z^d*A^i=(1-z)^i*z^(d-i) := by
  have h : 1-z=z*A := by linear_combination m.symm
  rw [h,mul_pow,mul_right_comm,←pow_add,Nat.add_sub_of_le e]

lemma bidegrees (m : (A+1)*(G Q*G T)=1) (e : i≤ d) (u : j≤ d) (v : k≤ d) :
    (G Q*G T)^d*(A^i*Q^j*T^k)∈panel F Q T (3*d) (3*d) := by
  rw [←mul_assoc,←mul_assoc,cancelled m e,mul_assoc _ (Q^j)]
  have c := geo_prod (F:=F) (Q:=Q) (T:=T)
  have l := panel_mul (panel_mul (panel_pow (Submodule.sub_mem _ panel_one c) i)
    (panel_pow c (d-i))) (tile (F:=F) (Q:=Q) (T:=T) u v)
  exact panel_le (by omega : i*2+(d-i)*2+d≤3*d) (by omega : i*2+(d-i)*2+d≤3*d) l

lemma after (m : φ (output a q r)=0) :
    (φ a+1)*(G (φ q)*G (φ r)) = 1 := by
  unfold output at m
  rw [map_sub,map_one,map_mul,map_mul,map_add,map_one,mapped,mapped,mul_assoc] at m
  exact sub_eq_zero.mp m

lemma clear (m : φ (output a q r)=0) (h : x∈box F a q r d) :
    (G (φ q)*G (φ r))^d*φ x∈panel F (φ q) (φ r) (3*d) (3*d) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i,j,k⟩,rfl⟩ := hx
    simp only [powers,map_mul,map_pow]
    exact bidegrees (after m) (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
      (Nat.le_of_lt_succ k.isLt)
  | zero => rw [map_zero,mul_zero];exact Submodule.zero_mem _
  | add _ _ _ _ u v => rw [map_add,mul_add];exact Submodule.add_mem _ u v
  | smul _ _ _ u => rw [map_smul,mul_smul_comm];exact Submodule.smul_mem _ _ u

#print axioms cancelled
#print axioms bidegrees
#print axioms after
#print axioms clear
end
end SigmaContact
