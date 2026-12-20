import SigmaContactConnection

/-! The leading restriction is linear on each successive vanishing space. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {ρ : K → R} {n : ℕ} {x y : K}

variable (h : Test W U D ρ)
include h

lemma Test.scale (a : x∈W) (z : van D ρ n x) (c : F) :
    ρ (D^[n] (c • x)) = c • ρ (D^[n] x) := by
  induction n generalizing x c with
  | zero => exact h.mul c a
  | succ n ih =>
    obtain ⟨d,e⟩ := h.scalar c
    obtain ⟨l,q⟩ := van_succ.mp z
    rw [iterate_succ_apply,iterate_succ_apply,e,
      h.sum (W.smul_mem c (h.stable a)) (W.smul_mem d a), ih (h.stable a) (shift z),ih a l,
      q, smul_zero,add_zero]

lemma Test.zero (n : ℕ) : ρ (D^[n] 0)=0 := by
  have a := h.sum (W.zero_mem) W.zero_mem n
  rw [zero_add] at a
  exact (add_left_cancel (show ρ (D^[n] 0)+ρ (D^[n] 0)=ρ (D^[n] 0)+0
    from a.symm.trans (add_zero _).symm))

def Test.level (n : ℕ) : Submodule F K where
  carrier := {x | x∈W ∧ van D ρ n x}
  zero_mem' := ⟨W.zero_mem,fun i _ => h.zero i⟩
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨W.add_mem a c,fun i hi => by rw [h.sum a c, b _ hi, d _ hi, add_zero]⟩
  smul_mem' := by
    rintro c x ⟨a,b⟩
    exact ⟨W.smul_mem c a,fun i hi => by
      rw [h.scale a (fun j hj => b j (lt_trans hj hi)),b _ hi,smul_zero]⟩

def Test.coeff (n : ℕ) : h.level n →ₗ[F] U where
  toFun x := ⟨ρ (D^[n] x.val), h.into (h.iter x.property.1 n)⟩
  map_add' a b := Subtype.ext (h.sum a.property.1 b.property.1 n)
  map_smul' c x := Subtype.ext (h.scale x.property.1 x.property.2 c)

#print axioms Test.scale
#print axioms Test.zero
#print axioms Test.level
#print axioms Test.coeff
end
end SigmaContact
