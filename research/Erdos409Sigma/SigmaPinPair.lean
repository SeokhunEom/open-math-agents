import SigmaPinBounds

/-! Obtain a natural representative of either prime at every short offset. -/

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
open SigmaPackBox (Low Fit width)
open SigmaTri (field)
open SigmaQuint (Window origin node here Offset)
variable {d : ℕ} {A Q : ℕ → ℕ → ℕ} {j : Offset u N}
open SigmaTri (val source)
open SigmaQuint (pick next Captures zero)
variable {I : Type} {Z : I → U u}

lemma primes (w : Window u N d A Q) (j : Offset u N) :
    (∀ᶠ i in u,(pick A j i).Prime) ∧ (∀ᶠ i in u,(pick Q j i).Prime) ∧
      ∀ᶠ i in u,limit N d i < pick Q j i := by
  have f := (w.chain j).mono fun i h => h.1 (j.val i) (Nat.le_succ _)
  exact ⟨f.mono fun _ h => h.1,f.mono fun _ h => h.2.1,
    f.mono fun _ h => h.2.2.2.2.2.2.1⟩

lemma pair (l : Tendsto N u atTop) (w : Window u N d A Q) (j : Offset u N) :
    Low u (box N) (here A j) ∧ Low u (box N) (here Q j) := by
  have s := w.series l
  refine ⟨low ⟨pick A j,?_,rfl⟩,low ⟨pick Q j,?_,rfl⟩⟩
  · filter_upwards [s.cell j,s.high] with i f e
    exact (Nat.le_mul_of_pos_right _ (pow_pos f.px.pos 2)).trans
      (f.cap.trans (Nat.pow_le_pow_left e _))
  filter_upwards [s.cell j,s.high] with i f e
  exact (SigmaTri.rootBound f).trans (Nat.pow_le_pow_left e _)

lemma inside (w : Window u N d A Q) (e : Captures l A Q T)
    (f : SigmaQuint.Basis l A Q T Z) (t : I) :
    Z t∈field l T ∧ Low u (box N) (Z t) := by
  have b := SigmaQuint.row_locus w e (f.holds t)
  exact ⟨b.1,low b.2⟩

#print axioms primes
#print axioms pair
#print axioms inside
end
end SigmaPin
