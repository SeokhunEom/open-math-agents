import SigmaContactSlices

/-! Vanishing to order N costs at most N times the dimension of the restricted space. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {ρ : K → R} {n : ℕ} {x y : K}

variable (h : Test W U D ρ)
include h
lemma Test.kernel (n : ℕ) :
    (LinearMap.ker (h.coeff n)).map (h.level n).subtype = h.level (n+1) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x.property.1,van_succ.mpr ⟨x.property.2,congrArg Subtype.val
      (LinearMap.mem_ker.mp hx)⟩⟩
  rintro x ⟨a,b⟩
  obtain ⟨c,d⟩ := van_succ.mp b
  exact ⟨⟨x,a,c⟩,LinearMap.mem_ker.mpr (Subtype.ext d),rfl⟩

variable [FiniteDimensional F W] [FiniteDimensional F U]

lemma Test.step (n : ℕ) :
    finrank F (h.level n) ≤ finrank F U + finrank F (h.level (n+1)) := by
  have : FiniteDimensional F (h.level n) :=
    Submodule.finiteDimensional_of_le (show h.level n≤ W from fun _ hx => hx.1)
  rw [←h.kernel n,Submodule.finrank_map_subtype_eq,
    ←(h.coeff n).finrank_range_add_finrank_ker]
  exact Nat.add_le_add_right (Submodule.finrank_le _) _

lemma Test.count (n : ℕ) :
    finrank F W ≤ n*finrank F U + finrank F (h.level n) := by
  induction n with
  | zero =>
    have z : h.level 0 = W :=
      le_antisymm (fun _ hx => hx.1) (fun _ hx => ⟨hx,fun i hi => (Nat.not_lt_zero i hi).elim⟩)
    rw [z,zero_mul,zero_add]
  | succ n ih =>
    rw [Nat.succ_mul,add_assoc]
    exact ih.trans (Nat.add_le_add_left (h.step n) _)

theorem Test.bound (e : ∀ x∈W, van D ρ n x → x=0) :
    finrank F W ≤ n*finrank F U := by
  have s : h.level n=⊥ := bot_unique fun x hx => e x hx.1 hx.2
  have t := h.count n
  rw [s,finrank_bot,add_zero] at t
  exact t

#print axioms Test.kernel
#print axioms Test.step
#print axioms Test.count
#print axioms Test.bound
end
end SigmaContact
