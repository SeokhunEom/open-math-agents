import SigmaWaveLevel

/-! Transport subpower lists through polynomially related levels when one level and label determine the other pair. -/

namespace SigmaWave
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain constants)
open SigmaLookup (lookup Short Small mem_lookup)
open SigmaGenericPair (variableAt)
open SigmaWidePath (Tables)
variable {u : Ultrafilter ℕ} {M L R : ℕ → ℕ} {l : Tendsto M u atTop}
variable {X : Type} {f : ℕ → X} {k : ℕ} {C : ℕ → Finset ℕ} {j n : ℕ}
variable {r : Tendsto R u atTop}

lemma transfer (l : Tendsto M u atTop)
    {J B : Type} {c : ℕ → J} {b : ℕ → B} {d : ℕ → B → ℕ × J}
    (e : ∀ᶠ i in u,d (R i) (b i)=(M i,c i))
    (n : ℕ) (p : 0< n) (w : ∀ᶠ i in u,M i≤ R i^n) (s : Small u M c f) : Small u R b f := by
  intro m
  obtain ⟨A,t,v⟩ := s (m*n)
  let V := fun i j => A (d i j).1 (d i j).2
  refine ⟨fun i j => if (V i j).card^m≤ i then V i j else ∅,?_,?_⟩
  · filter_upwards [eventually_ge_atTop 1] with i h
    intro j
    split
    · assumption
    simpa only [card_empty] using (Nat.pow_le_pow_left (Nat.zero_le 1) m).trans
      (by simpa only [one_pow] using h)
  filter_upwards [e,l.eventually t,v,w] with i a t v w
  have y : V (R i) (b i)=A (M i) (c i) := by simp [V,a]
  have g := (t (c i)).trans w
  rw [pow_mul] at g
  rw [y,ite_eq_left (le_of_pow_le_pow_left₀ p.ne' (Nat.zero_le _) g)]
  exact v

#print axioms transfer
end
end SigmaWave
