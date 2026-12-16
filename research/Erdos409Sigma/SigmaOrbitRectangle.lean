import SigmaOrbitLeibniz

/-! Multiply two finite sums by collecting terms of fixed total index. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma rectangle {f g : ℕ → K} {n m : ℕ}
    (a : ∀ i ≥ n,f i=0) (b : ∀ i ≥ m,g i=0) :
    (∑ i∈range n, f i)*(∑ j∈range m, g j) =
    ∑ k∈range (n+m), ∑ i∈range (k+1),f i*g (k-i) := by
  rw [sum_mul_sum,sum_sigma' (range n) (fun _ : ℕ => range m)
    (fun i j => f i*g j),sum_sigma' (range (n+m)) (fun k => range (k+1))
      (fun k i => f i*g (k-i))]
  refine sum_bij_ne_zero (fun x _ _ => ⟨x.1+x.2,x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h _
    simp only [mem_sigma,mem_range] at h ⊢
    omega
  · rintro ⟨i,j⟩ _ _ ⟨k,l⟩ _ _ e
    have h := congrArg Sigma.fst e
    have r := congrArg (fun z : Σ _i : ℕ, ℕ => z.2) e
    change i+j=k+l at h
    change i=k at r
    have : j=l := by omega
    rw [r,this]
  · rintro ⟨k,i⟩ h u
    simp only [mem_sigma,mem_range] at h
    change f i*g (k-i) ≠ 0 at u
    have c : i < n := lt_of_not_ge fun d => u (by rw [a i d,zero_mul])
    have d : k-i < m := lt_of_not_ge fun d => u (by rw [b _ d,mul_zero])
    refine ⟨⟨i,k-i⟩,mem_sigma.mpr ⟨mem_range.mpr c,mem_range.mpr d⟩,u,?_⟩
    change (⟨i+(k-i),i⟩ : Σ _i : ℕ, ℕ) = ⟨k,i⟩
    rw [show i+(k-i)=k by omega]
  · rintro ⟨i,j⟩ _ _
    exact congrArg (fun s => f i*g s) (Nat.add_sub_cancel_left i j).symm

#print axioms rectangle
end
end SigmaOrbit
