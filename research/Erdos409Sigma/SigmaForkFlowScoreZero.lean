import SigmaForkFlowDeep
import SigmaForkFlowOutputs

/-! If the first cofactor has a single weight, every leading score vanishes. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeight.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F} {E : Derivation F K K}
variable {i₁ i₂ i₃ i₄ : F} {r₁ y₁ b₁ x₁ : K}

theorem score_zero [CharZero F] (H : Outputs D A B b r x y)
    (l : Head D o b i₁ b) (p : Head D o r i₂ r₁)
    (s : Head D o y i₃ y₁) (f : Head D o x i₄ x₁) :
    o i₁=0 ∧ o i₂=0 ∧ o i₃=0 ∧ o i₄=0 := by
  obtain ⟨a,c⟩ := sign H p s
  have n : ¬0<o i₂+o i₃ := by
    intro pos
    exact H.before (quadratic (pure H.left H.dA H.nA H.right H.dB H.nB l p s f pos))
  have e := flow_score H.left H.dA H.nA l p s (add_nonneg a c)
  have j := sum_zero H l p s f
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma zero_only (t : Packet D V b) (k : Set.InjOn o (insert 0 t.support : Finset F))
    (h : p∈t.support) (i : o p=0) (j : ∀ u∈t.support,o u≤o p)
    (n : (-o) s=0) (l : ∀ u∈t.support,o s≤o u) :
    b∈part D 0 := by
  change -o s=0 at n
  have z (u) (hu : u∈t.support) : u=0 := by
    apply k (mem_insert_of_mem hu) (mem_insert_self _ _)
    rw [map_zero]
    linarith [j _ hu,l _ hu]
  have r := t.only h (fun u hu => (z u hu).trans (z p h).symm)
  rw [r,←z p h]
  exact t.spec _ h

#print axioms score_zero
#print axioms zero_only
end
end SigmaForkFlow
