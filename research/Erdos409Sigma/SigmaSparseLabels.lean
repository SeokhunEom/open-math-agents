import SigmaNewtonTransition

/-! Sublinear numbers of labels stay sublinear after a uniformly bounded choice in each fibre. -/

namespace SigmaLabels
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
variable {u : Ultrafilter ℕ} {N x y : ℕ → ℕ}
variable {J K : Type} {c : ℕ → J} {v : ℕ → K}
variable {A B : Set ℕ} {S T : Finset ℕ} {n k : ℕ}

variable [DecidableEq J] [DecidableEq K]

def Few (u : Ultrafilter ℕ) (N : ℕ → ℕ) (c : ℕ → J) :=
  ∃ A∈u,∀ k : ℕ,∀ᶠ n in atTop,∀ S : Finset ℕ, AtLevel N A n S → k*(S.image c).card<n

lemma Few.of_list {L : ℕ → Finset J}
    (h : ∀ᶠ i in u, c i∈L (N i)) (t : ∀ k : ℕ,∀ᶠ n in atTop,k*(L n).card<n) :
    Few u N c := by
  refine ⟨{i | c i∈L (N i)},Ultrafilter.mem_coe.mp h,fun k => ?_⟩
  filter_upwards [t k] with n g
  intro S e
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card ?_)) g
  rintro _ h
  obtain ⟨i,a,rfl⟩ := mem_image.mp h
  exact (e i a).2 ▸ (show c i∈L (N i) from (e i a).1)

lemma projected (S : Finset ℕ) (c : ℕ → J) (v : ℕ → K)
    (t : ∀ b : J,∀ T : Finset ℕ,T ⊆ S → (∀ i∈T,c i=b) → (T.image v).card≤ k) :
    (S.image v).card ≤ (S.image c).card*k := by
  let f := fun b => (S.filter fun i => c i=b).image v
  have h : S.image v ⊆ (S.image c).biUnion f := by
    intro i a
    obtain ⟨j,b,rfl⟩ := mem_image.mp a
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ b,mem_image_of_mem _ (mem_filter.mpr ⟨b,rfl⟩)⟩
  exact (card_le_card h).trans (card_biUnion_le_card_mul _ _ _ fun a _ =>
    t _ _ (filter_subset _ _) (fun _ b => (mem_filter.mp b).2))

lemma Few.refine (z : Few u N c) (p : A∈u)
    (t : ∀ n b,∀ T : Finset ℕ,AtLevel N A n T → (∀ i∈T,c i=b) → (T.image v).card≤ k) :
    Few u N v := by
  obtain ⟨B,b,h⟩ := z
  refine ⟨A∩B,inter_mem p b,fun m => ?_⟩
  filter_upwards [h (m*k)] with n g
  intro S e
  have r : (S.image v).card ≤ (S.image c).card*k := projected S c v
    (fun d T y w => t n d T (fun i a => ⟨(e i (y a)).1.1,(e i (y a)).2⟩) w)
  exact (Nat.mul_le_mul_left m r).trans_lt (by
    rw [mul_comm _ k,←mul_assoc]; exact g S (fun i a => ⟨(e i a).1.2,(e i a).2⟩))

lemma Few.choose (z : Few u N c) {F : J → Finset K}
    (h : ∀ᶠ i in u, v i∈F (c i)) (b : ∀ j,(F j).card≤ k) : Few u N v := by
  apply z.refine (A:={i | v i∈F (c i)}) (k:=k) (Ultrafilter.mem_coe.mp h)
  intro n j T p g
  apply (card_le_card _).trans (b j)
  intro y a
  obtain ⟨i,w,rfl⟩ := mem_image.mp a
  exact g i w ▸ (show v i∈F (c i) from (p i w).1)

theorem Few.rich (z : Few u N x) (h : Full u N) (b : Distinct u N x y) :
    Rich u N x y := by
  obtain ⟨A,a,g⟩ := z
  obtain ⟨B,f,e⟩ := b
  intro X hx k
  by_contra! no
  apply h (X ∩ (A ∩ B)) (inter_mem hx (inter_mem a f))
  intro m
  filter_upwards [g (m*k)] with n r
  intro S t
  have p : S.card≤(S.image x).card*k := by
    apply SigmaArc.cover_count S (S.image x) (fun i j => x i=j) k
      (fun i hi => ⟨_,mem_image_of_mem _ hi,rfl⟩)
    intro j _ T y' b'
    by_contra! v
    have d (i) (hi : i∈T) := t i (y' hi)
    refine no n j _ v (fun i w => ⟨(d i w).1.1,(d i w).2⟩) b' ?_
    intro i hi j hj u'
    exact e i (d i hi).1.2.2 j (d j hj).1.2.2 ((d i hi).2.trans (d j hj).2.symm)
      ((b' _ hi).trans (b' _ hj).symm) u'
  exact (Nat.mul_le_mul_left m p).trans_lt (by
    rw [mul_comm _ k,←mul_assoc];exact r S (fun i w => ⟨(t i w).1.2.1,(t i w).2⟩))

#print axioms Few.of_list
#print axioms projected
#print axioms Few.refine
#print axioms Few.choose
#print axioms Few.rich
end
end SigmaLabels
