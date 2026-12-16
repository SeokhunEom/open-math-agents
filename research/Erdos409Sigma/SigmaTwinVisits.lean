import SigmaTwinGraphs

/-! Count occurrences of each ordered pair of slopes in the interior of a quartic path. -/

namespace SigmaTwin
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaTurning (Before nextVal state)
open SigmaDyadic (Edge Transfer)
variable {P Q T : ℚ[X]} {m n v w x : ℚ} {q r a b s t : ℤ}
variable {K i j : ℕ} {F : ℕ → ℚ[X]} {X₀ Y₀ : ℕ → ℤ} {G : ℕ → ℚ}
open SigmaDyadic (Chain)

theorem increase (h : Chain K F X₀ Y₀ G) (p : ∀ i<K,3 ≤ Y₀ i)
    (a : i < j) (b : j ≤ K) : Before (F i) (F j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have y := precedes (h j b) (p j b)
    rcases Nat.lt_or_eq_of_le (show i ≤ j by omega) with t|rfl
    · exact (ih t (by omega)).trans y
    exact y

lemma visits {S : Finset ℕ} (h : Chain K F X₀ Y₀ G) (p : ∀ i<K,3 ≤ Y₀ i)
    (a : ∀ i ∈ S,0 < i ∧ i+3 < K)
    (b : ∀ i ∈ S,(G i,G (i+1))=(m,n)) : S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl|⟨i,t⟩
  · simp
  obtain ⟨z,k⟩ := a i t
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (b i t)
  have e := unit_num (h.unit z (by omega))
  have d := unit_num (h.unit (Nat.succ_pos i) (by omega))
  have f : Function.Injective fun j : ↥S => F j.val := by
    intro u v g
    apply Subtype.ext
    obtain ⟨_,s⟩ := a _ u.property
    obtain ⟨_,l⟩ := a _ v.property
    change F u.val=F v.val at g
    rcases lt_trichotomy u.val v.val with t'|t'|t'
    · have q := increase h p t' (by omega)
      rw [g] at q
      exact q.irrefl.elim
    · exact t'
    have q := increase h p t' (by omega)
    rw [g] at q
    exact q.irrefl.elim
  suffices t : ∀ j : ↥S,Possible (F j.val) (G i) (G (i+1)) by
    simpa using graphs _ f e d t
  rintro ⟨j,u⟩
  obtain ⟨_,w⟩ := a _ u
  obtain ⟨k₁,k₂⟩ := Prod.mk.inj (b _ u)
  rw [←k₁,←k₂]
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,h j (by omega),h (j+1) (by omega),h (j+2) (by omega),
    unit_num (h.unit (Nat.succ_pos (j+1)) w)⟩

#print axioms increase
#print axioms visits
end
end SigmaTwin
