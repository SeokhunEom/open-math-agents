import SigmaContactSlope

/-! Bidegree bounds for spans of powers of the two residues. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

def panel (F : Type) [Field F] [Algebra F R] (Q T : R) (i j : ℕ) :=
  Submodule.span F {b | ∃ x≤ i, ∃ y≤ j, Q^x*T^y=b}

lemma tile (e : i≤ i') (h : j≤ j') :
    Q^i*T^j∈panel F Q T i' j' := Submodule.subset_span ⟨_,e,_,h,rfl⟩

lemma panel_le (e : i≤ i') (h : j≤ j') : panel F Q T i j ≤ panel F Q T i' j' := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_,a,_,b,rfl⟩
  exact tile (a.trans e) (b.trans h)

lemma panel_mul (u : z∈panel F Q T i j) (v : w∈panel F Q T i' j') :
    z*w∈panel F Q T (i+i') (j+j') := by
  induction u using Submodule.span_induction with
  | mem z h =>
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    induction v using Submodule.span_induction with
    | mem w e =>
      obtain ⟨l,hl,m,hm,rfl⟩ := e
      rw [mul_mul_mul_comm,←pow_add,←pow_add]
      exact tile (Nat.add_le_add hx hl) (Nat.add_le_add hy hm)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
    | smul _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a

lemma panel_one : (1:R)∈panel F Q T i j := by
  simpa using (tile (F:=F) (Q:=Q) (T:=T) (Nat.zero_le i) (Nat.zero_le j))

lemma panel_pow (h : z∈panel F Q T i j) (n : ℕ) :
    z^n∈panel F Q T (n*i) (n*j) := by
  induction n with
  | zero => rw [pow_zero]; exact panel_one
  | succ n ih => rw [pow_succ,Nat.succ_mul,Nat.succ_mul]; exact panel_mul ih h

#print axioms tile
#print axioms panel_le
#print axioms panel_mul
#print axioms panel_one
#print axioms panel_pow
end
end SigmaContact
