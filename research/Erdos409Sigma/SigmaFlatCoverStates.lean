import SigmaFlatCoverRecords

/-! One list of bounded cardinality now works simultaneously for every admissible chain, also at quintic height with four transitions. -/

namespace SigmaFlatCover
noncomputable section
open Finset Filter Module MvPolynomial
open scoped Classical
open SigmaSaving (entries Margin Equation initial states representatives agree present four)
open SigmaSieve (Chain)
open SigmaPaint (point)
variable {I : Type} {m d K L M D : ℕ}

theorem uniform (mp : 0 < m) (dp : 0 < D) :
    ∃ K d L : ℕ, 0 < K ∧ 0 < L ∧ ∀ᶠ M : ℕ in atTop,
      ∃ (E : Finset ℕ) (V : Finset (Equation m)),
        E.card^(K+1) < M^K ∧ V.card ≤ L ∧
        (∀ p ∈ V,p ≠ 0 ∧ p ∈ restrictDegree _ ℚ d) ∧
        ∀ a q,Chain M m a q → Margin m D M q a →
          initial q a ∈ E ∨ ∃ p ∈ V,aeval (point (entries m q a)) p = 0 := by
  obtain ⟨K,d,L,k,l,t⟩ := covering mp dp
  refine ⟨K,d,L,k,l,?_⟩
  filter_upwards [t] with M h
  obtain ⟨q,a,w,v⟩ := representatives m D M
  obtain ⟨R,V,r,b,c,j⟩ := h q a (fun i => (w i).2.1) v
  refine ⟨R.image Subtype.val,V,(Nat.pow_le_pow_left card_image_le _).trans_lt r,b,c,?_⟩
  intro y x e u
  let i : ↥(states m D M) := ⟨initial x y,present e u⟩
  rcases j i with z|z
  · exact .inl (mem_image.mpr ⟨i,z,rfl⟩)
  rw [agree e (w i).1 (w i).2.2.symm]
  exact .inr z

theorem common_four :
    ∃ K d L : ℕ, 0 < K ∧ 0 < L ∧ ∀ᶠ M : ℕ in atTop,
      ∃ (E : Finset ℕ) (V : Finset (MvPolynomial (Option (Fin 4)) ℚ)),
        E.card^(K+1) < M^K ∧ V.card ≤ L ∧
        (∀ p ∈ V,p ≠ 0 ∧ p ∈ restrictDegree _ ℚ d) ∧
        ∀ a q,Chain M 4 a q →
          a 0*q 0^2 ∈ E ∨ ∃ p ∈ V,aeval (point (entries 4 q a)) p = 0 := by
  obtain ⟨K,d,L,k,l,t⟩ := uniform (m:=4) (D:=1) (by decide) (by decide)
  refine ⟨K,d,L,k,l,?_⟩
  filter_upwards [t,eventually_ge_atTop 256] with M h b
  obtain ⟨E,V,r,w,c,j⟩ := h
  exact ⟨E,V,r,w,c,fun a q e => j a q e (four b e)⟩

#print axioms uniform
#print axioms common_four
end
end SigmaFlatCover
