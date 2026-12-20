import SigmaContactStrips

/-! Two strips have linear dimension in the width of the square of exponents. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

def flat (Q T : R) (i j : ℕ) (z : Fin (i+1) × Fin (j+1)) := Q^z.1.val*T^z.2.val

lemma as_flat : panel F Q T i j = Submodule.span F (Set.range (flat Q T i j)) := by
  apply congrArg (Submodule.span F)
  ext x
  constructor
  · rintro ⟨l,a,m,b,rfl⟩
    exact ⟨(⟨l,Nat.lt_succ_iff.mpr a⟩,⟨m,Nat.lt_succ_iff.mpr b⟩),rfl⟩
  rintro ⟨⟨l,m⟩,rfl⟩
  exact ⟨l.val,Nat.lt_succ_iff.mp l.isLt,m.val,Nat.lt_succ_iff.mp m.isLt,rfl⟩

instance : FiniteDimensional F (panel F Q T i j) := by
  rw [as_flat]
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

lemma panel_dim : finrank F (panel F Q T i j) ≤ (i+1)*(j+1) := by
  rw [as_flat]
  have h := finrank_range_le_card (R:=F) (flat Q T i j)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  exact h

instance : FiniteDimensional F (edge F Q T n) := by unfold edge; infer_instance

lemma edge_dim : finrank F (edge F Q T n) ≤ 8*(n+1) := by
  unfold edge
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    ((Nat.add_le_add panel_dim panel_dim).trans ?_)
  omega

#print axioms as_flat
#print axioms panel_dim
#print axioms edge_dim
end
end SigmaContact
