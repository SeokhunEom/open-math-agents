import SigmaOrbitCoefficient

/-! Find an eigenvector of minimum grade. No element of the stable space can lie strictly below it. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

def Floor (D : Derivation F K K) (V : Submodule F K) (o : F →+ ℚ) (p : F) :=
  ∀ q : F, ∀ w∈V, w≠0 → D w=q • w → o p ≤ o q

variable [IsAlgClosed F] [FiniteDimensional F V]

lemma under (c : ∀ t∈V,D t∈V) {l : ℚ} (u : x∈V) (b : x∈lower D o l)
    (n : x≠0) : ∃ q : F,∃ y∈V, y≠0 ∧ D y=q • y ∧ o q < l := by
  let W := V ⊓ lower D o l
  have : FiniteDimensional F W :=
    Submodule.finiteDimensional_of_le (show W ≤ V from inf_le_left)
  have s : ∀ z∈W,D z∈W := fun z e => ⟨c _ e.1,lower_map e.2⟩
  obtain ⟨q,y,i,j,w⟩ := find_eigen (show x∈W from ⟨u,b⟩) n s
  have h : Depth D q y 0 y := ⟨by simp,by rw [apply_shift,w,sub_self],j⟩
  exact ⟨q,y,i.1,j,w,(show Head D o y q y from ⟨h.mem,j,by simp⟩).lt i.2⟩

lemma lowest (c : ∀ t∈V,D t∈V) (u : x∈V) (b : x∈lower D o 0) (n : x≠0) :
    ∃ p : F,∃ y∈V,y≠0 ∧ D y=p • y ∧ o p < 0 ∧ Floor D V o p := by
  let S : Set F := {p | ∃ y∈V,y≠0 ∧ D y=p • y}
  have e : S.Finite := by
    let T : Module.End F V := D.toLinearMap.restrict c
    apply T.finite_hasEigenvalue.subset
    rintro p ⟨y,v,n,h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := (⟨_,v⟩ : V))
      ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext h),fun t => n (congrArg Subtype.val t)⟩
  obtain ⟨q,y,v,h,f,t⟩ := under c u b n
  have m : q∈e.toFinset := e.mem_toFinset.mpr ⟨y,v,h,f⟩
  obtain ⟨p,g,a⟩ := exists_min_image _ o ⟨q,m⟩
  obtain ⟨w,s,l,k⟩ := e.mem_toFinset.mp g
  exact ⟨p,w,s,l,k,lt_of_le_of_lt (a q m) t,
    fun i z d j r => a i (e.mem_toFinset.mpr ⟨z,d,j,r⟩)⟩

lemma Floor.vanish (h : Floor D V o p) (c : ∀ t∈V,D t∈V) (u : x∈V)
    (b : x∈lower D o (o p)) : x=0 := by
  by_contra n
  obtain ⟨q,y,v,i,d,e⟩ := under c u b n
  exact (not_lt_of_ge (h q y v i d)) e

#print axioms under
#print axioms lowest
#print axioms Floor.vanish
end
end SigmaOrbit
