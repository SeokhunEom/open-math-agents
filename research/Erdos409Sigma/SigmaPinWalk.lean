import SigmaPinFrame
import SigmaCorrespondenceStep

/-! The next input coordinates can be compared with any eligible trial factorization of the equation. -/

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
open SigmaShortRank (Robust Spans promote)
open SigmaBox (Preserves locus Natural)

open SigmaCorrespondence (Step phi)
variable {j' : Offset u N}

lemma hop (l : Tendsto N u atTop) (w : Window u N d A Q)
    (e : ∀ i,j'.val i=j.val i+1) : Step (here A j) (here Q j) (here A j') (here Q j') := by
  have g₀ : j'.val = fun i => j.val i+1 := funext e
  have p : here A j'=val _ (next A) j := by
    change variableAt _ (fun i => A i (j'.val i))=_
    rw [g₀]
    rfl
  have q : here Q j'=val _ (next Q) j := by
    change variableAt _ (fun i => Q i (j'.val i))=_
    rw [g₀]
    rfl
  rw [p,q]
  unfold Step phi
  change source _ (next Q) (next A) j+1=_
  rw [(w.series l).eq]
  unfold SigmaRank.nextVal here
  ring

theorem Frame.compare (f : Frame l A Q T k Z) (w : Window u N d A Q)
    (s : Isolated l K (field l T : Set (U u))) (e : ∀ i,j'.val i=j.val i+1)
    (r : here Q j'∈SigmaQuint.span l Z) (p : y∈SigmaQuint.span l Z)
    (a : Step (here A j) (here Q j) x y) (g : Eligible l K y)
    (hx : Fit u (box N) K x) (hy : Fit u (box N) K y) :
    ∃ t∈constants l,Narrow u K t ∧ y=t*here Q j' ∧ here A j'=t^2*x := by
  have m : x*y^2=here A j'*here Q j'^2 := add_right_cancel (Eq.trans a (Eq.symm (hop l w e)))
  have v := primes w j'
  have z := f.inside w p
  exact ratio s z (div_mem z (f.inside w r)) m g v.1 v.2.1 (den hx) (den hy)

#print axioms hop
#print axioms Frame.compare
end
end SigmaPin
