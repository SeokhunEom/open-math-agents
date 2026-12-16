import SigmaFlatCoverStates

/-! Reduce the logarithmic list to an absolute bound by applying the hereditary concentration theorem before the transfer. -/

namespace SigmaStateRules
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J K H : Type} {V W : ℕ → Finset J}
variable {X : ℕ → I → Prop} {Y : I → K} {P : ℕ → I → J → Prop} {g : ℕ → I}

theorem bounded :
    ∃ k d L : ℕ, 0<k ∧ 0<d ∧ 0<L ∧ ∀ᶠ N : ℕ in atTop,
      ∃ (E : Finset ℕ) (V : Finset Rule),
      E.card^(k+1) ≤ N^k ∧ V.card ≤ L ∧
      ∀ a q,Chain N 4 a q → (∀ j≤3,a j^9 ≤ N^10 ∧ q j^9 ≤ N^10) →
        a 0*q 0^2∈E ∨ ∃ F∈V,Fits d F ∧ Predicts F (a 0) (q 0) (q 1) (q 2) := by
  obtain ⟨K,b,L,_,l,t⟩ := SigmaFlatCover.uniform (m:=2) (D:=2) (by decide) (by decide)
  obtain ⟨d,p,v⟩ := equations b
  let k := 2*(K+(2*d+1)+1)-1
  refine ⟨k,d,L*d,by dsimp [k];omega,p,by positivity,?_⟩
  filter_upwards [t,v,eventually_ge_atTop (L^(2*(d+1))),eventually_ge_atTop 256,
    eventually_ge_atTop (2^(2*(K+(2*d+1)+1)))] with N h y r g z
  obtain ⟨E,U,w,c,i,j⟩ := h
  choose B A s m e using y
  have u : U.card^(2*(d+1)) ≤ N := (Nat.pow_le_pow_left c _).trans r
  have q := many B u (fun f _ => s f)
  have f : (E ∪ (U.biUnion B).image asState).card^(k+1) ≤ N^k := by
    dsimp [k]
    rw [Nat.sub_add_cancel (by omega)]
    exact add_errors w.le ((Nat.pow_le_pow_left card_image_le _).trans q) z
  refine ⟨_,U.biUnion A,f,?_,?_⟩
  · apply (card_biUnion_le_card_mul _ _ _ (fun i _ => m i)).trans
    exact Nat.mul_le_mul_right d c
  intro a q s n
  have S : Chain N 2 a q := ⟨fun i _ => s.1 i (by omega),fun i _ => s.2 i (by omega)⟩
  rcases j a q S (margin g S (n 0 (by decide))) with x|⟨P,hP,yP⟩
  · exact Or.inl (mem_union_left _ x)
  rw [entries_eq] at yP
  rcases e P a q s n ⟨(i P hP).2,(i P hP).1,yP⟩ with x|⟨F,mF,pF⟩
  · exact Or.inl (mem_union_right _ (mem_image.mpr
      ⟨_,mem_biUnion.mpr ⟨P,hP,x⟩,rfl⟩))
  exact Or.inr ⟨F,mem_biUnion.mpr ⟨P,hP,mF⟩,pF⟩

#print axioms bounded
end
end SigmaStateRules
