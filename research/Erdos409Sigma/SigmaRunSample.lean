import SigmaRunFree

/-! A sample from any sets that exceed a fixed fractional power of the level avoids every set of smaller order. -/

namespace SigmaLong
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
open SigmaDense (level support AtLevel)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X Y : Set ℕ}
variable {D k m : ℕ}

def Thin (D : ℕ) (N : ℕ → ℕ) (X : Set ℕ) :=
  ∀ k : ℕ,∀ᶠ m in atTop,∀ T : Finset ℕ, AtLevel N X m T → (k*T.card)^(D+1)< m^D

lemma thin_empty (N : ℕ → ℕ) : Thin D N ∅ := by
  intro k
  filter_upwards [eventually_gt_atTop 0] with m hm
  intro T h
  have : T=∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => (h i hi).1)
  simpa [this] using (pow_pos hm D)

lemma Thin.mono (e : Thin D N X) (s : Y ⊆ X) : Thin D N Y := by
  intro k
  filter_upwards [e k] with m hm
  exact fun t h => hm t (fun i hi => ⟨s (h _ hi).1,(h _ hi).2⟩)

lemma Thin.union (e : Thin D N X) (f : Thin D N Y) : Thin D N (X ∪ Y) := by
  intro k
  filter_upwards [e (2*k),f (2*k)] with m hm hn
  intro t h
  let p := fun i => i∈X
  have x := hm (t.filter p) (fun i a => ⟨(mem_filter.mp a).2,(h i (mem_filter.mp a).1).2⟩)
  have y := hn (t.filter (fun i => ¬p i)) (fun i a =>
    ⟨(h i (mem_filter.mp a).1).1.resolve_left (mem_filter.mp a).2,(h i (mem_filter.mp a).1).2⟩)
  have r := card_filter_add_card_filter_not p (s := t)
  by_cases z : (t.filter p).card≤(t.filter (fun i => ¬p i)).card
  · apply lt_of_le_of_lt _ y
    apply Nat.pow_le_pow_left
    rw [mul_comm 2 k,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  apply lt_of_le_of_lt _ x
  apply Nat.pow_le_pow_left
  rw [mul_comm 2 k,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

def largeFilter (D : ℕ) (N : ℕ → ℕ) (X : Set ℕ) : Filter ℕ where
  sets := {Y | Thin D N (X \ Y)}
  univ_sets := by simpa using thin_empty (D:=D) N
  sets_of_superset := by
    intro A B e s
    exact Thin.mono e (fun i hi => ⟨hi.1,fun a => hi.2 (s a)⟩)
  inter_sets := by
    intro A B e f
    apply Thin.mono (Thin.union e f)
    intro i h
    by_cases y : i∈A
    · exact Or.inr ⟨h.1,fun z => h.2 ⟨y,z⟩⟩
    exact Or.inl ⟨h.1,y⟩

def Full (D : ℕ) (u : Ultrafilter ℕ) (N : ℕ → ℕ) := ∀ X : Set ℕ, X∈u → ¬Thin D N X

lemma thin_low (N : ℕ → ℕ) (k : ℕ) : Thin D N {i | ¬ k≤ N i} := by
  intro t
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0] with m h p
  intro T e
  have a : T=∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
    (e _ hi).1 ((e _ hi).2.symm ▸ h)
  simpa [a] using (pow_pos p D)

theorem sample (h : ¬Thin D N X) :
    ∃ u : Ultrafilter ℕ, X∈u ∧ Tendsto N u atTop ∧ Full D u N := by
  have : (largeFilter D N X).NeBot := by
    rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    change ¬Thin D N (X \ ∅)
    simpa using h
  let u := Ultrafilter.of (largeFilter D N X)
  have get (Y : Set ℕ) (e : Thin D N (X \ Y)) : Y∈u :=
    Ultrafilter.mem_coe.mp (Ultrafilter.of_le _ (show Y∈largeFilter D N X from e))
  refine ⟨u,get X (by simpa using thin_empty (D:=D) N),tendsto_atTop.mpr ?_,?_⟩
  · intro k
    exact get {i | k≤ N i} ((thin_low (D:=D) N k).mono (fun _ hx => hx.2))
  intro Y m e
  have n := get Yᶜ (e.mono (fun _ h => not_not.mp h.2))
  exact (show (Y ∩ Yᶜ).Nonempty from Filter.nonempty_of_mem
    (inter_mem (Ultrafilter.mem_coe.mpr m) (Ultrafilter.mem_coe.mpr n))).elim
    fun _ t => t.2 t.1

lemma many {T : ℕ → Finset ℕ} (e : ∃ᶠ m in atTop,m^D ≤ (k*(T m).card)^(D+1))
    (t : ∀ m,AtLevel N X m (T m)) : ¬Thin D N X := by
  intro h
  obtain ⟨m,p,q⟩ := (e.and_eventually (h k)).exists
  exact (not_lt_of_ge p) (q _ (t m))

theorem at_positions {T : ℕ → Finset ℕ} (e : ∃ᶠ m in atTop,m^D ≤ (k*(T m).card)^(D+1)) :
    ∃ u : Ultrafilter ℕ,support T∈u ∧ Tendsto level u atTop ∧ Full D u level := by
  apply sample
  let A (m : ℕ) := (T m).image (Nat.pair m)
  have w (m) : (A m).card=(T m).card := by
    apply card_image_of_injective
    intro i j h
    simpa using congrArg Nat.unpair h
  refine many (T := A) (k := k) (e.mono fun m hm => by rwa [w]) ?_
  intro m i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  simp [SigmaDense.support,level,hj]

#print axioms thin_empty
#print axioms Thin.mono
#print axioms Thin.union
#print axioms largeFilter
#print axioms thin_low
#print axioms sample
#print axioms many
#print axioms at_positions
end
end SigmaLong
