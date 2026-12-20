import SigmaBeaconIntegral

/-! A nonzero integral coordinate has a conjugate of absolute value at least one in every containing number field. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}
variable {K : Type} [Field K] (ι ψ : K →+* ℂ)
variable {u w o m n : K}

lemma large_conjugate [NumberField K] (a : IsIntegral ℤ (ι m)) (k : ι m≠0) :
    ∃ σ : K →+* ℂ, 1≤‖σ m‖ := by
  have f : IsIntegral ℤ m := by
    let : Algebra K ℂ := ι.toAlgebra
    exact (isIntegral_algebraMap_iff (R:=ℤ) (A:=K) (B:=ℂ)).mp a
  let t : NumberField.RingOfIntegers K := ⟨m,f⟩
  have g : t≠0 := by
    intro h
    have d : m=0 := congrArg Subtype.val h
    exact k (by rw [d,map_zero])
  obtain ⟨σ,l⟩ := NumberField.exists_conjugate_one_le_norm g
  exact ⟨σ,l⟩

lemma finite_field (a : IsIntegral ℚ A) (b : IsIntegral ℚ Q) (c : IsIntegral ℚ R) :
    ∃ F : IntermediateField ℚ ℂ, A∈F ∧ Q∈F ∧ R∈F ∧ FiniteDimensional ℚ F := by
  let S : Set ℂ := {A,Q,R}
  have t : S.Finite := ((Set.finite_singleton R).insert Q).insert A
  have : Finite S := t.to_subtype
  refine ⟨IntermediateField.adjoin ℚ S,IntermediateField.subset_adjoin ℚ S (by simp [S]),
    IntermediateField.subset_adjoin ℚ S (by simp [S]),
    IntermediateField.subset_adjoin ℚ S (by simp [S]),?_⟩
  apply IntermediateField.finiteDimensional_adjoin
  intro z h
  simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl <;> assumption

#print axioms large_conjugate
#print axioms finite_field
end
end SigmaBeacon
