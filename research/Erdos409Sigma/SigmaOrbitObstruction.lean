import SigmaOrbitInvariance

/-! Specialize at A = 0 and A = 4/3. The first value forces an eigenvector and the second forces its nonzero scalar translate to be a square. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
variable {E : Derivation F K K} {c : K}

omit [CharZero F] in
lemma inv_fixed (k : D x=0) : D (x⁻¹)=0 := by
  have h := inv_eigen (p:=0) (show D x=(0:F) • x by rw [k,zero_smul])
  simpa using h

variable [CharZero K] [IsAlgClosed F]

theorem obstruction (e : b*r^2=a*x^2+(3*a-4))
    (a₁ : D a=0) (b₁ : D b≠0)
    (h : E a=1) (c : E (E b)=0) (d : D (E b)=0) (i : E b≠0)
    (u : E^[n] x=0) (v : E^[m] r=0)
    (j : x∈pool D) (l : r∈pool D) (f : b∈pool D) (k : ∀ y∈pool D,E y∈pool D) :
    False := by
  let B := b-a*E b
  have o : D B≠0 := by
    rw [show D B=D b by simp [B,D.leibniz,a₁,d]]
    exact b₁
  have nb : B≠0 := fun z => o (z ▸ D.map_zero)
  have z₀ := sample e h c u v 0
  have z₁ := sample e h c u v (4/3)
  have r₀ := eval_pool k l (fixed (show D (0-a)=0 by rw [map_sub,map_zero,a₁,sub_zero])) v
  have bn : B ∈ pool D := Submodule.sub_mem _ f (product_mem (fixed a₁) (fixed d))
  have w : B*((value E (0-a) r)^2*(-4:K)⁻¹)=1 := by
    dsimp only [B]
    rw [←mul_assoc]
    have g : (b-a*E b)*value E (0-a) r^2 = -4 := by linear_combination z₀
    rw [g,mul_inv_cancel₀ (by norm_num)]
  obtain ⟨p,y⟩ := eigen bn (product_mem (product_mem r₀ r₀)
    (fixed (inv_fixed (show D (-4)=0 by rw [map_neg,numeral D 4,neg_zero]))))
    (show B*(value E (0-a) r*value E (0-a) r*(-4:K)⁻¹)=1 by rw [←sq]; exact w)
  have np : p≠0 := fun p₀ => o (by rw [y,p₀,zero_smul])
  have z : D (4/3)=0 := by
    rw [div_eq_mul_inv,D.leibniz,inv_fixed (numeral D 3),numeral D 4]
    simp
  have r₁ : D (4/3-a)=0 := by rw [map_sub,z,a₁,sub_zero]
  have m₁ : D (4/3*E b)=0 := by simp [D.leibniz,z,d]
  obtain ⟨s,t⟩ := nonsquare y nb np m₁ (mul_ne_zero (by norm_num) i) z
    (by norm_num) (eval_pool k j (fixed r₁) u) (eval_pool k l (fixed r₁) v)
    (show (B+4/3*E b)*value E (4/3-a) r^2=4/3*value E (4/3-a) x^2 by
      dsimp only [B]
      linear_combination z₁)
  exact simple e h c u v _ s t

#print axioms inv_fixed
#print axioms obstruction
end
end SigmaOrbit
