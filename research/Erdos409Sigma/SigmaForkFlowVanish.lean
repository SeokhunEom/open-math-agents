import SigmaForkFlowScoreZero

/-! The two ends of the weight interval force all four coordinates to have weight zero. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeight.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F} {E : Derivation F K K}
variable {i₁ i₂ i₃ i₄ : F} {r₁ y₁ b₁ x₁ : K}

theorem zero_weights [CharZero F] (H : Outputs D A B b r x y)
    (j : b∈pool D) (k : r∈pool D) (l : x∈pool D) (m : y∈pool D) :
    b∈part D 0 ∧ x∈part D 0 ∧ r∈part D 0 ∧ y∈part D 0 := by
  obtain ⟨C⟩ := expansion j
  obtain ⟨R⟩ := expansion k
  obtain ⟨X⟩ := expansion l
  obtain ⟨Y⟩ := expansion m
  obtain ⟨o,h⟩ := grading (insert 0 (C.support ∪ R.support ∪ X.support ∪ Y.support))
  have hC : Set.InjOn o (insert 0 C.support : Finset F) := by
    apply h.mono
    intro p hp
    simp only [Finset.coe_insert,Finset.coe_union,Set.mem_insert_iff,Set.mem_union] at hp ⊢
    tauto
  have iC : Set.InjOn o C.support :=
    hC.mono (fun _ hu => mem_insert_of_mem hu)
  obtain ⟨Cp,pC,Ch,Cb⟩ := C.big H.nb iC
  obtain ⟨Cn,nC,Cg,Cs⟩ := C.small H.nb iC
  have hR : Set.InjOn o (insert 0 R.support : Finset F) := by
    apply h.mono
    intro p hp
    simp only [Finset.coe_insert,Finset.coe_union,Set.mem_insert_iff,Set.mem_union] at hp ⊢
    tauto
  have iR : Set.InjOn o R.support :=
    hR.mono (fun _ hu => mem_insert_of_mem hu)
  obtain ⟨Rp,pR,Rh,Rb⟩ := R.big H.nr iR
  obtain ⟨Rn,nR,Rg,Rs⟩ := R.small H.nr iR
  have hX : Set.InjOn o (insert 0 X.support : Finset F) := by
    apply h.mono
    intro p hp
    simp only [Finset.coe_insert,Finset.coe_union,Set.mem_insert_iff,Set.mem_union] at hp ⊢
    tauto
  have iX : Set.InjOn o X.support :=
    hX.mono (fun _ hu => mem_insert_of_mem hu)
  obtain ⟨Xp,pX,Xh,Xb⟩ := X.big H.nx iX
  obtain ⟨Xn,nX,Xg,Xs⟩ := X.small H.nx iX
  have hY : Set.InjOn o (insert 0 Y.support : Finset F) := by
    apply h.mono
    intro p hp
    simp only [Finset.coe_insert,Finset.coe_union,Set.mem_insert_iff,Set.mem_union] at hp ⊢
    tauto
  have iY : Set.InjOn o Y.support :=
    hY.mono (fun _ hu => mem_insert_of_mem hu)
  obtain ⟨Yp,pY,Yh,Yb⟩ := Y.big H.ny iY
  obtain ⟨Yn,nY,Yg,Ys⟩ := Y.small H.ny iY
  have e := sum_zero H Ch Rh Yh Xh
  have e' := sum_zero H Cg Rg Yg Xg
  change -o Cn + -o Xn=0 at e'
  have pos : b=C.piece Cp := C.only pC (fun t ht =>
    iC ht pC (by linarith [Cb _ ht,Cs _ ht,Xb _ nX]))
  have neg : b=C.piece Cn := C.only nC (fun t ht =>
    iC ht nC (by linarith [Cb _ ht,Cs _ ht,Xb _ nX]))
  rw [←pos] at Ch
  rw [←neg] at Cg
  obtain ⟨a₁,a₂,a₃,a₄⟩ := score_zero H Ch Rh Yh Xh
  obtain ⟨b₁,b₂,b₃,b₄⟩ := score_zero H Cg Rg Yg Xg
  exact ⟨zero_only C hC pC a₁ Cb b₁ Cs,zero_only X hX pX a₄ Xb b₄ Xs,
    zero_only R hR pR a₂ Rb b₂ Rs,zero_only Y hY pY a₃ Yb b₃ Ys⟩

#print axioms zero_weights
end
end SigmaForkFlow
