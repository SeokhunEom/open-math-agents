import SigmaRouteFrame

/-! Compare true and predicted states over a common box at a separately specified prime threshold. -/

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
open SigmaCorrespondence (Step phi)
variable {j' : Offset u N}

open SigmaUltralog (N_mul N_add N_eq)
open SigmaRank (nextVal)
lemma Window.eq (w : Window u N d A Q) (j : Offset u N) :
    source u (next Q) (next A) j=nextVal (here Q j) (here A j) := by
  have o : SigmaUltralog.N u (fun _ => 1)=1 := by
    unfold SigmaUltralog.N
    simp only [Nat.cast_one]
    exact map_one (liftQ u)
  have t : ∀ᶠ i in u,next A j i*next Q j i^2=nextVal (pick Q j i) (pick A j i) := by
    filter_upwards [w.chain j] with i h
    apply Nat.add_right_cancel (m := 1)
    unfold next pick
    rw [h.2 (j.val i) (Nat.lt_succ_self _)]
    unfold nextVal
    ring
  change SigmaUltralog.N u (next A j) * SigmaUltralog.N u (next Q j)^2 =
    nextVal (SigmaUltralog.N u (pick Q j)) (SigmaUltralog.N u (pick A j))
  rw [←SigmaRank.eval_state,N_eq t]
  simp only [nextVal,sq,N_mul,N_add,o]

lemma hop (_l : Tendsto N u atTop) (w : Window u N d A Q)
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
  rw [w.eq]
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

#print axioms Window.eq
#print axioms hop
#print axioms Frame.compare
end
end SigmaRoute
