import SigmaPinNarrow

/-! A narrow element can be read from the two positive small integers, since the sign stabilizes. -/

namespace SigmaPin
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaGenericPair (variableAt)
open SigmaTables (constants plain)
open SigmaLookup (Short lookup on_label)
open SigmaWidePath (Tables)
open SigmaTiny (Thin)
variable {u : Ultrafilter ℕ} {N K L : ℕ → ℕ} {l : Tendsto N u atTop}
variable {T : Set (U u)} {x y z : U u} {a q : ℕ → ℕ} {k : ℕ}

lemma Narrow.label (l : Tendsto N u atTop) (e : Narrow u K x) :
    ∃ a q : ℕ → ℕ,(∀ᶠ i in u,0< a i ∧ a i≤ K i^2) ∧ (∀ᶠ i in u,0< q i ∧ q i≤ K i^2) ∧
      x∈lookup l (fun i => (a i,q i)) := by
  have f (i) (b : Thin (K i^2) (x.rep i)) := b
  unfold Thin at f
  choose! a q p j r w y using f
  refine ⟨a,q,e.mono (fun i t => ⟨p i t,j i t⟩),e.mono (fun i t => ⟨r i t,w i t⟩),?_⟩
  have h := e.mono fun i t => y i t
  rw [←mk_rep x]
  rcases Ultrafilter.eventually_or.mp h with g|g
  · have v : liftQ u x.rep = liftQ u (fun i => (a i:ℚ)/q i) := mk_eq_mk.mpr g
    rw [v]
    exact on_label l (fun i => (a i,q i)) (fun _ p => (p.1:ℚ)/p.2)
  have v : liftQ u x.rep = liftQ u (fun i => -((a i:ℚ)/q i)) := mk_eq_mk.mpr g
  rw [v]
  exact on_label l (fun i => (a i,q i)) (fun _ p => -((p.1:ℚ)/p.2))

#print axioms Narrow.label
end
end SigmaPin
