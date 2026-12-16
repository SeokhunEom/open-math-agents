import SigmaProjectionFrame

/-! The entries of each row remain linearly independent over the other rows. -/

namespace SigmaProjection
noncomputable section
open Filter Finset IntermediateField Module OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open scoped Classical
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
variable {I J B : Type} {x : Bool → L} {v : J → L}
variable [CharZero E] {φ : I → L →ₐ[K] E} {G : IntermediateField K E}

def Closed (K : Type) [Field K] (L : Type) [Field L] [Algebra K L] :=
  ∀ x : L,IsAlgebraic K x → ∃ y : K,algebraMap K L y=x

omit [CharZero E] in
lemma algebraic_part (c : Closed K L) (f : L →ₐ[K] E) {S : IntermediateField K E}
    (m : S ≤ f.fieldRange) : S ⊓ algebraicClosure K E = ⊥ := by
  apply bot_unique
  intro x h
  obtain ⟨y,rfl⟩ := AlgHom.mem_fieldRange.mp (m h.1)
  obtain ⟨z,e⟩ := c y ((isAlgebraic_algHom_iff f f.injective).mp
    (mem_algebraicClosure_iff.mp h.2))
  rw [←e,AlgHom.commutes]
  exact IntermediateField.algebraMap_mem _ _

theorem row (a : Generic x φ) (c : Closed K L) (i : I)
    (s : LinearIndependent K v) (m : ∀ j,v j∈Surface K x) :
    LinearIndependent (others x φ i).acl (φ i ∘ v) := by
  let H := Surface K x
  let T := H.map (φ i)
  have h : T ≤ (φ i).fieldRange := by
    intro y g
    obtain ⟨z,_,e⟩ := (mem_map _).mp g
    exact AlgHom.mem_fieldRange.mpr ⟨z,e⟩
  have k : T ≤ Surface K (φ i ∘ x) := by
    apply (map_acl_le (φ i) (adjoin K (Set.range x))).trans
    rw [adjoin_map,←Set.range_comp]
  have b := (AlgebraicDisjoint.of_ai (A:=T) (own a i) k).acl
  have d : T.LinearDisjoint (others x φ i).acl := by
    refine linearDisjoint_iff_algPart.mpr ⟨b.mono (le_acl T) le_rfl,?_⟩
    rw [algebraic_part c _ h]
    exact LinearDisjoint.bot_left _ _ _
  apply d.li (s.map' (φ i).toLinearMap (LinearMap.ker_eq_bot.mpr (φ i).injective))
  exact fun j => (mem_map _).mpr ⟨_,m j,rfl⟩

#print axioms algebraic_part
#print axioms row
end
end SigmaProjection
