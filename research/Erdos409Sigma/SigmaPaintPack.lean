import SigmaPaintSelect

/-! Pack disjoint interpolation bases until the remaining points lie in a single hypersurface. -/

namespace SigmaPaint
noncomputable section
open Matrix Module Finset MvPolynomial
open scoped Classical
variable {H I : Type} [Fintype H] {d c D : ℕ}

def Packed (x : I → H → ℕ) (T : Set (Cube H D → I)) :=
  (∀ f ∈ T, ((grid D x).submatrix f id).det ≠ 0) ∧
    ∀ f ∈ T, ∀ g ∈ T, ∀ i j, f i = g j → f = g ∧ i = j

lemma pack [Fintype I] (x : I → H → ℕ) (D : ℕ) :
    ∃ (T : Set (Cube H D → I)) (g : T × Cube H D ↪ I),
      (∀ t, ((grid D x).submatrix (fun j => g (t,j)) id).det ≠ 0) ∧
      Thin (fun i : {i // i ∉ Set.range g} => x i) D := by
  let A := {T : Set (Cube H D → I) | Packed x T}
  have a : A.Nonempty := ⟨∅,by change Packed x (D := D) ∅; simp [Packed]⟩
  obtain ⟨T,h,l⟩ := (Set.toFinite A).exists_maximal a
  change Packed x T at h
  let g : T × Cube H D ↪ I := ⟨fun z => z.1.val z.2,by
    rintro ⟨f,i⟩ ⟨k,j⟩ e
    obtain ⟨u,v⟩ := h.2 _ f.property _ k.property i j e
    exact Prod.ext (Subtype.ext u) v⟩
  refine ⟨T,g,fun t => h.1 _ t.property,?_⟩
  rcases select (fun i : {i // i ∉ Set.range g} => x i) D with v|⟨f,e⟩
  · exact v
  let w : Cube H D → I := fun i => (f i).val
  have fresh (j) : w j ∉ Set.range g := (f j).property
  have b : insert w T ∈ A := by
    constructor
    · rintro k (rfl|m)
      · exact e
      exact h.1 k m
    rintro k (rfl|m) p (rfl|n) i j c
    · exact ⟨rfl,f.injective (Subtype.ext c)⟩
    · exact (fresh i ⟨(⟨_,n⟩,j),c.symm⟩).elim
    · exact (fresh j ⟨(⟨_,m⟩,i),c⟩).elim
    exact h.2 _ m _ n i j c
  have hw : w ∈ T := l b (Set.subset_insert _ _) (Set.mem_insert _ _)
  let j : Cube H D := fun _ => 0
  exact (fresh j ⟨(⟨_,hw⟩,j),rfl⟩).elim

#print axioms pack
end
end SigmaPaint
