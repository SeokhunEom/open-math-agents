import SigmaCorrespondenceRelation

/-! Obtain one recurrence simultaneously on every residue class of a positive shift. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {P : Path F} {u v p h : ℤ} {W : Submodule F L}

lemma first (P : Path F) (n : ℕ) [FiniteDimensional F W]
    (a : ∀ i : ℤ,0 ≤ i → Inside P W i) :
    ∃ d : ℕ,∃ c : Fin (d+1) → F,∀ i : ℕ,i < n → Both c P i := by
  let V := Fin n → Bool → W
  let v (j : ℕ) (i : Fin n) (b : Bool) : W :=
    if b then ⟨P.A (i.val+(j:ℤ)),(a _ (by omega)).1⟩
    else ⟨P.Q (i.val+(j:ℤ)),(a _ (by omega)).2⟩
  obtain ⟨d,c,k⟩ := dependence F V v
  refine ⟨d,c,?_⟩
  intro i h
  have e (b : Bool) := congrArg (fun w : V => ((w ⟨i,h⟩ b : W):L)) k
  simp only [V,Finset.sum_apply,Pi.smul_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower] at e
  constructor
  · exact e true
  exact e false

#print axioms first
end
end SigmaCorrespondence
