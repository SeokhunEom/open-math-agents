import SigmaContactCorner

/-! Repeated reduction at the corner retains only powers with one exponent below four. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

lemma reduce (h : Q^4*T^4∈edge F Q T 4) (i j : ℕ) :
    Q^(i+4)*T^(j+4) ∈ panel F Q T (i+3) (j+4) ⊔ panel F Q T (i+4) (j+3) := by
  obtain ⟨x,a,y,b,e⟩ := Submodule.mem_sup.mp h
  have z : Q^i*T^j∈panel F Q T i j := tile le_rfl le_rfl
  have g := Submodule.add_mem (panel F Q T (i+3) (j+4) ⊔ panel F Q T (i+4) (j+3))
    (Submodule.mem_sup_left (panel_mul z a)) (Submodule.mem_sup_right (panel_mul z b))
  rw [←mul_add,e] at g
  rw [pow_add,pow_add,mul_mul_mul_comm]
  exact g

lemma strips (h : Q^4*T^4∈edge F Q T 4) (n : ℕ) :
    panel F Q T n n ≤ edge F Q T n := by
  have key (k : ℕ) (i j : ℕ) (lo : i≤ n) (hi : j≤ n) (bound : i+j≤ k) :
      Q^i*T^j∈edge F Q T n := by
    induction k using Nat.strong_induction_on generalizing i j with
    | h k ih =>
      by_cases e : i≤3
      · exact Submodule.mem_sup_left (tile e hi)
      by_cases f : j≤3
      · exact Submodule.mem_sup_right (tile lo f)
      obtain ⟨i,rfl⟩ : ∃ i', i=i'+4 := ⟨i-4,by omega⟩
      obtain ⟨j,rfl⟩ : ∃ j', j=j'+4 := ⟨j-4,by omega⟩
      refine (show panel F Q T (i+3) (j+4) ⊔ panel F Q T (i+4) (j+3) ≤
        edge F Q T n from ?_) (reduce h i j)
      apply sup_le <;> apply Submodule.span_le.mpr <;> rintro _ ⟨u,h₁,v,h₂,rfl⟩ <;>
        exact ih (u+v) (by omega) u v (by omega) (by omega) le_rfl
  apply Submodule.span_le.mpr
  rintro _ ⟨i,a,j,b,rfl⟩
  exact key _ i j a b le_rfl

#print axioms reduce
#print axioms strips
end
end SigmaContact
