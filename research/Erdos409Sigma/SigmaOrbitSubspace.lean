import SigmaOrbitPlace
import SigmaOrbitUnits

/-! Produce stable finite-dimensional subspaces and a nonzero eigenvector in each nonzero one. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma combine {U V : Submodule F K} (u : ∀ z∈U,D z∈U) (v : ∀ z∈V,D z∈V) :
    ∀ z∈U ⊔ V,D z∈U ⊔ V := by
  intro z h
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
  exact Submodule.mem_sup.mpr ⟨D x,u x hx,D y,v y hy,(map_add D x y).symm⟩

def Held (D : Derivation F K K) (x : K) :=
  ∃ V : Submodule F K,FiniteDimensional F V ∧ x∈V ∧ ∀ t∈V,D t∈V

lemma held_zero (D : Derivation F K K) : Held D 0 :=
  ⟨⊥,inferInstance,by simp,by simp⟩

lemma held_shift (d : Held D (shift D p x)) : Held D x := by
  obtain ⟨V,t,b,c⟩ := d
  let U := Submodule.span F ({x} : Set K)
  have l : FiniteDimensional F U := FiniteDimensional.span_singleton F x
  have i : x∈U := Submodule.subset_span (Set.mem_singleton x)
  refine ⟨V ⊔ U,inferInstance,Submodule.mem_sup_right i,?_⟩
  intro y hy
  obtain ⟨a,ha,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [map_add,D.map_smul]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (c a ha)) (Submodule.smul_mem _ s ?_)
  exact Submodule.mem_sup.mpr ⟨_,b,_,U.smul_mem p i,sub_add_cancel _ _⟩

lemma held_piece (h : Depth D p x n y) : Held D x := by
  induction n generalizing x with
  | zero =>
    rw [h.start]
    apply held_shift (p:=p)
    rw [h.stop]
    exact held_zero _
  | succ n ih => exact held_shift (ih h.step)

lemma held (e : x∈pool D) : Held D x := by
  refine Submodule.iSup_induction (motive := Held D) _ e ?_ (held_zero _) ?_
  · intro p w f
    by_cases b : w=0
    · rw [b]; exact held_zero _
    obtain ⟨n,v,h⟩ := depth f b
    exact held_piece h
  rintro a b ⟨U,i,m,p⟩ ⟨V,j,n,q⟩
  exact ⟨U ⊔ V,inferInstance,Submodule.mem_sup.mpr ⟨_,m,_,n,rfl⟩,combine p q⟩

lemma find_eigen [IsAlgClosed F] [FiniteDimensional F V] (v : x∈V) (u : x≠0)
    (c : ∀ y∈V,D y∈V) : ∃ p : F,∃ y∈V,y≠0 ∧ D y=p • y := by
  obtain ⟨t⟩ := packet c v
  obtain ⟨p,hp⟩ := t.nonempty u
  obtain ⟨n,y,g⟩ := depth (t.spec p hp) (t.ne p hp)
  exact ⟨p,y,terminal c (t.mem p hp) g,g.nonzero,g.base⟩

#print axioms combine
#print axioms held_zero
#print axioms held_shift
#print axioms held_piece
#print axioms held
#print axioms find_eigen
end
end SigmaOrbit
