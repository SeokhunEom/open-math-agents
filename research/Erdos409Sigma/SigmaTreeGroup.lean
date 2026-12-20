import SigmaTreeSeal

/-! Partition a finite antichain by its next coefficient pair. -/

namespace SigmaTree
noncomputable section
open Filter Finset SigmaProbes SigmaMinor SigmaIndex
open SigmaForecast (Duo)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}
variable {D E F : ℕ → Duo I} {M : Model I}
variable [Fintype I]
variable {α β : Type} {S U : Finset α} {x y : α}
variable {z : α → ℕ → Duo I} {len : α → ℕ}

lemma popular (t : S.Nonempty) (f : α → β) :
    ∃ x∈S,∃ U : Finset α,x∈U ∧ U⊆S ∧ (∀ y∈U,f y=f x) ∧
      S.card≤ U.card*(S.image f).card := by
  let g (y : β) := S.filter (fun x => f x=y)
  obtain ⟨a,b,c⟩ := (S.image f).exists_max_image (fun y => (g y).card) (t.image f)
  obtain ⟨x,h,rfl⟩ := mem_image.mp b
  refine ⟨x,h,g (f x),mem_filter.mpr ⟨h,rfl⟩,filter_subset _ _,
    fun _ m => (mem_filter.mp m).2,?_⟩
  apply card_le_mul_card_image_of_maps_to (fun y v => mem_image_of_mem f (s:=S) v)
  exact c

structure Family (M : Model I) (k : ℕ) (S : Finset α)
    (z : α → ℕ → Duo I) (len : α → ℕ) : Prop where
  path : ∀ x∈S,Path M (z x) (len x)
  diff : ∀ x∈S,∀ y∈S,Same (z x) (z y) (min (len x) (len y)) → x=y
  shared : ∀ x∈S,∀ y∈S,∀ i,i< len x → i< len y → Shared (2*k) (z x i) (z y i)

def Block (j : ℕ) (S : Finset α) (z : α → ℕ → Duo I) (len : α → ℕ) :=
  (∀ x∈S,j≤ len x) ∧ ∀ x∈S,∀ y∈S,Same (z x) (z y) j

lemma Family.sub (w : Family M k S z len) (h : U⊆S) : Family M k U z len :=
  ⟨fun _ t => w.path _ (h t),fun _ t _ u => w.diff _ (h t) _ (h u),
    fun _ t _ u => w.shared _ (h t) _ (h u)⟩

omit [Fintype I] in
lemma Block.next (w : Block j S z len) (v : ∀ x∈S,j< len x)
    (h : U⊆S) (e : ∀ y∈U,z y j=z x j) : Block (j+1) U z len :=
  ⟨fun _ t => v _ (h t),fun _ t _ u =>
    (w.2 _ (h t) _ (h u)).succ ((e _ t).trans (e _ u).symm)⟩

#print axioms popular
#print axioms Family.sub
#print axioms Block.next
end
end SigmaTree
