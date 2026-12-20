import SigmaControlledNext

/-! A clean match extends to the entire right half of the word. -/

namespace SigmaControlled
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : SigmaCorrespondence.Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {a q r b c t w u v a' q' r' b' c' t' w' : L}
open SigmaCorrespondence (Axes phi flow compare_flow Separates Step generated Compatible implicit_value)
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {s s' : L}
variable {P : Route F} {u v p h : ℤ} {W : Submodule F L}

lemma Known.step (s : Known G P W u p k) (a : 2 ≤ p)
    (h : Clean P (Interval P u m) (Interval P u (p.toNat+m+1))) (b : m+1 ≤ k)
    (f : G.Fixes F) (w : Stable G P W) : Known G P W u p (k+1) := by
  obtain ⟨g,e⟩ := w.endomorphism f
  have z := s.next e a h b f w
  constructor
  · intro i l r
    by_cases y : i < k
    · exact s.1 i l y
    rwa [show i=k by omega]
  intro i l r
  by_cases y : i < k+p
  · exact s.2 i l y
  rw [show u+i=u+p+k by omega]
  exact w.image z (s.2 k (by omega) (by omega))

lemma Known.after (s : Known G P W u p (m+1)) (a : 2 ≤ p)
    (h : Clean P (Interval P u m) (Interval P u (p.toNat+m+1)))
    (f : G.Fixes F) (w : Stable G P W) (v : ℤ) (l : u ≤ v) :
    Match G P v (v+p) ∧ Inside P W v := by
  have z : ∀ k : ℕ,Known G P W u p (m+1+k) := by
    intro k
    induction k with
    | zero => exact s
    | succ k ih => exact ih.step a h (by omega) f w
  have d := z (v-u).toNat
  have r := d.1 (v-u) (by omega) (by omega)
  have e := d.2 (v-u) (by omega) (by omega)
  rw [show u+(v-u)=v by omega] at r e
  rw [show u+p+(v-u)=v+p by omega] at r
  exact ⟨r,e⟩

#print axioms Known.step
#print axioms Known.after
end
end SigmaControlled
