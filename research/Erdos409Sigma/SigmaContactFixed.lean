import SigmaContactExpansion

/-! If the derivative preserves the residue ideal, the same constraint follows from the expansion alone. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}
variable {b c : Cube d}

lemma relation {I : Type} (u : I → R) {B : Finset I} {i : I}
    (h : i∈B) (e : ∑ j∈B,u j=0) :
    u i∈Submodule.span F (u '' (↑B \ {i})) := by
  have t := Finset.sum_erase_add _ u h
  rw [e,add_comm] at t
  rw [eq_neg_of_add_eq_zero_left t]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro j hj
  obtain ⟨a,b⟩ := Finset.mem_erase.mp hj
  exact Submodule.subset_span ⟨j,⟨b,a⟩,rfl⟩

theorem fixed (f : Flow F D) (e : D a=(-2*(1+s)) • a) (p : D q=q) (h : D r=s • r)
    (m : φ (output a q r)=0) (g : ∀ z, φ z=0 → φ (D z)=0)
    {i : Cube 2} (j : i∈terms) (nz : φ (powers a q r 2 i)≠0) :
    Resonance D s 6 := by
  by_contra z
  apply nz
  have l : ∑ k∈terms,φ (powers a q r 2 k)=0 := by rw [←map_sum,expansion,m]
  change φ.toLinearMap (powers a q r 2 i)∈(⊥ : Submodule F R)
  refine project_set (B:=⊥) (β:=rate s) (g:=φ.toLinearMap) (S:=↑terms \ {i})
    (u:=powers a q r 2) f g (measured f e p h i) (measured f e p h)
    (relation (φ.toLinearMap ∘ powers a q r 2) j l) ?_
  intro k hk a₀
  obtain ⟨u,v⟩ := aligned (d:=2) z a₀
  exact (hk.2 (unique hk.1 j u.symm v.symm)).elim

#print axioms relation
#print axioms fixed
end
end SigmaContact
