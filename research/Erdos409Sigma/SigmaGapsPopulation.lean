import SigmaGapsWide

/-! Sample positions at full density in the middle of increasingly long rows. -/

namespace SigmaGaps
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}

structure Population (u : Ultrafilter ℕ) (N p : ℕ → ℕ) : Prop where
  top : Tendsto N u atTop
  full : Full u N
  mid : ∀ᶠ i in u,N i≤4*p i ∧ 2*p i≤N i
  separate : ∀ i j,N i=N j → p i=p j → i=j

abbrev first (i : ℕ) := i.unpair.1
abbrev pos (i : ℕ) := i.unpair.2

lemma dense (L : Tendsto J atTop atTop) :
    ¬Thin (J ∘ first) {i | J (first i)≤4*pos i ∧ 2*pos i≤J (first i)} := by
  intro t
  obtain ⟨k,w,n⟩ := ((L.eventually (t 16)).and (L.eventually (eventually_ge_atTop 32))).exists
  let f := fun x => Nat.pair k (J k/4+1+x)
  have fi : Function.Injective f := by
    intro i j e
    have h := congrArg pos e
    simp only [pos,f,Nat.unpair_pair] at h
    omega
  have y := w ((range (J k/8)).image f) (by
    intro i b
    obtain ⟨r,h,rfl⟩ := mem_image.mp b
    have := mem_range.mp h
    simp only [Set.mem_ofPred_eq,f,first,pos,Function.comp_apply,Nat.unpair_pair,and_true]
    omega)
  rw [card_image_of_injective _ fi,card_range] at y
  omega

theorem population (g : StrictMono J) :
    ∃ u : Ultrafilter ℕ,Population u (J ∘ first) pos := by
  obtain ⟨u,t,w,x⟩ := SigmaDense.sample (dense g.tendsto_atTop)
  refine ⟨u,w,x,Ultrafilter.mem_coe.mpr t,?_⟩
  intro i j e z
  have h : first i=first j := g.injective e
  calc i = Nat.pair (first i) (pos i) := (Nat.pair_unpair i).symm
       _ = Nat.pair (first j) (pos j) := by rw [h,z]
       _ = j := Nat.pair_unpair j

#print axioms dense
#print axioms population
end
end SigmaGaps
