import SigmaRouteBasis

/-! A basis with stable rank for the enlarged level. -/

namespace SigmaRoute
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
open SigmaQuint (origin node here Offset)
variable {d : ℕ} {A Q : ℕ → ℕ → ℕ} {j : Offset u N}
open SigmaTri (val source)
open SigmaQuint (pick next zero)
variable {I : Type} {Z : I → U u}
open SigmaShortRank (Robust Spans promote)
open SigmaBox (Preserves locus Natural)

open SigmaPin (low box den Narrow Eligible Isolated prime_ne ratio robust preserve one Screen
  passed large Allows rule chosen select listed eligible natural inc Relates Match label nonzero)

lemma primes (w : Window u N d A Q) (j : Offset u N) :
    (∀ᶠ i in u,(pick A j i).Prime) ∧ (∀ᶠ i in u,(pick Q j i).Prime) ∧
      ∀ᶠ i in u,limit N d i < pick Q j i := by
  have f := (w.chain j).mono fun i h => h.1 (j.val i) (Nat.le_succ _)
  exact ⟨f.mono fun _ h => h.1,f.mono fun _ h => h.2.1,
    f.mono fun _ h => h.2.2.2.2.2.1⟩

lemma pair (_l : Tendsto N u atTop) (w : Window u N d A Q) (j : Offset u N) :
    Low u (box N) (here A j) ∧ Low u (box N) (here Q j) := by
  exact ⟨low (w.natural j).1,low (w.natural j).2⟩

lemma inside (w : Window u N d A Q) (e : Captures l A Q T)
    (f : SigmaQuint.Basis l A Q T Z) (t : I) :
    Z t∈field l T ∧ Low u (box N) (Z t) := by
  have b := row_locus w e (f.holds t)
  exact ⟨b.1,low b.2⟩

lemma list_free (w : Window u N d A Q) (h : Captures l A Q T)
    (f : SigmaQuint.Basis l A Q T Z) : LinearIndependent (Tables l) Z :=
  promote l (fun i => (row_locus w h (f.holds i)).2.bounded l) f.free

structure Frame (l : Tendsto N u atTop) (A Q : ℕ → ℕ → ℕ) (T : Set (U u)) (k : ℕ)
    (Z : I → U u) : Prop where
  captured : Captures l A Q T
  stable : Robust l (field l T : Set (U u)) k
  basis : SigmaQuint.Basis l A Q T Z
  free : LinearIndependent (Tables l) Z

theorem frame (l : Tendsto N u atTop) (w : Window u N d A Q) :
    ∃ (T : Set (U u)) (k : ℕ) (I : Type) (_ : Fintype I) (Z : I → U u),
      Frame l A Q T k Z := by
  obtain ⟨T,h⟩ := w.captures l
  obtain ⟨k,e⟩ := robust l h.finite h.natural
  obtain ⟨I,i,Z,f⟩ := basis w h (preserve e)
  exact ⟨T,k,I,i,Z,h,e,f,list_free w h f⟩

lemma Frame.low (f : Frame l A Q T k Z) (w : Window u N d A Q) :
    ∀ t,Low u (box N) (Z t) := fun t => (inside w f.captured f.basis t).2

lemma Frame.inside (f : Frame l A Q T k Z) (w : Window u N d A Q)
    (v : x∈SigmaQuint.span l Z) : x∈field l T :=
  basis_inside f.basis w f.captured v

#print axioms primes
#print axioms pair
#print axioms frame
#print axioms Frame.low
#print axioms Frame.inside
end
end SigmaRoute
