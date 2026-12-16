import SigmaProjectionDefect

/-! Lift a prescribed variation simultaneously at all sample points. -/

namespace SigmaProjection
noncomputable section
open Filter Finset IntermediateField Module OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open scoped Classical
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
variable {I J B : Type} {x : Bool → L} {v : J → L}
variable [CharZero E] {φ : I → L →ₐ[K] E} {G : IntermediateField K E}
variable [Fintype I] [DecidableEq I] {f : I → L}

variable {D : I → Bool → Derivation K E E} {s t : Bool × I → E}
variable {W : I → I ⊕ Bool → E}

omit [CharZero E] [DecidableEq I] in
lemma adjust (e : Interpolate W s) (i : I)
    (a : LinearIndependent E (augmented W D i)) (y : Bool → E) :
    ∃ u : Bool → E,∀ j,∑ b,u b*residual s j (D i b ∘ W i)=y j := by
  let V : I ⊕ Bool → E := Sum.elim (fun _ => 0) y
  have k : V ∈ Submodule.span E (Set.range (augmented W D i)) := by
    rw [a.span_eq_top_of_card_eq_finrank (by rw [finrank_pi])]
    exact Submodule.mem_top
  obtain ⟨r,f⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp k
  refine ⟨fun j => r (.inr j),fun j => ?_⟩
  have g : residual s j V=y j := by simp [residual,V]
  rw [←f,map_sum,Fintype.sum_sum_type] at g
  simpa only [map_smul,augmented,Sum.elim_inl,Sum.elim_inr,vanish e,mul_zero,sum_const_zero,
    zero_add,smul_eq_mul] using g

omit [CharZero E] [DecidableEq I] in
lemma spread (a : ∀ i,LinearIndependent E (augmented W D i))
    (off : ∀ i j,i≠j → ∀ b t,D i b (W j t)=0) (e : Interpolate W s)
    (y : I → Bool → E) :
    ∃ d : Derivation K E E, ∀ i j,∑ t,W i (.inl t)*d (s (j,t))=y i j := by
  choose u h using fun i => adjust e i (a i) (y i)
  let d := ∑ i,∑ b,u i b • D i b
  refine ⟨d,?_⟩
  intro i j
  rw [←variation e]
  have m : d ∘ W i = ∑ b,u i b • (D i b ∘ W i) := by
    funext t
    let v : Derivation K E E →+ E := ⟨⟨fun D => D (W i t),rfl⟩,fun _ _ => rfl⟩
    change v (∑ k,∑ b,u k b • D k b)=_
    simp only [map_sum,Finset.sum_apply,Pi.smul_apply,Function.comp_apply]
    change ∑ k,∑ b,u k b • D k b (W i t)=_
    rw [sum_eq_single i]
    · exact fun k _ v => sum_eq_zero fun b _ => by rw [off k i v,smul_zero]
    · simp
  rw [m,map_sum]
  simpa only [map_smul,smul_eq_mul] using h i j

#print axioms adjust
#print axioms spread
end
end SigmaProjection
