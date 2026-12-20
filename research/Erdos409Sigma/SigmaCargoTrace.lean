import SigmaCargoAppend

/-! Finite successions of fresh primes. Count the total output gain separately from the number of generators. -/

namespace SigmaCargo
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset IntermediateField
open SigmaTall (Step Slot field items)
open SigmaTables (constants Broad)
variable {u : Ultrafilter ℕ} {V L r : ℕ → ℕ} {l : Tendsto V u atTop} {w n k : ℕ}

structure Scale (w : ℕ) (u : Ultrafilter ℕ) (V L r : ℕ → ℕ) : Prop where
  low : ∀ᶠ n in u,V n ≤ L (V n)^2
  high : ∀ᶠ n in u,L (V n) ≤ V n
  pos : ∀ᶠ n in u,0< r n
  cap : ∀ᶠ n in u,r n ≤ L (V n)^w
  many : Broad u V r

structure Mark where
  x : ℕ → ℕ
  a : ℕ → ℕ
  d : ℕ → ℕ
  y : ℕ → ℕ
  b : ℕ → ℕ

def root (u : Ultrafilter ℕ) (p : Mark) := N u p.x

def input (u : Ultrafilter ℕ) (p : Mark) := N u p.a * root u p^2

structure Ready (w : ℕ) (l : Tendsto V u atTop) (L : ℕ → ℕ) (T : Set (U u)) (p : Mark) : Prop where
  row : ∀ᶠ n in u,Row w (L (V n)) (p.x n) (p.a n) (p.d n) (p.y n) (p.b n)
  cap : ∀ᶠ n in u,p.x n ≤ L (V n)^w
  state : input u p∈field l T
  coeff : N u p.d∈field l T
  fresh : root u p∉field l T

def Paid (u : Ultrafilter ℕ) (V L : ℕ → ℕ) (p : Mark) := ∀ᶠ n in u,L (V n)≤ p.y n

structure Trace (w : ℕ) (l : Tendsto V u atTop) (L r : ℕ → ℕ) (f : Fin n → Mark) (k : ℕ) : Prop where
  good : ∀ i,Ready w l L (past (root u) (N u r) f i) (f i)
  gain : ∀ᶠ j in u,L (V j)^k ≤ ∏ i,(f i).y j

variable {f : Fin n → Mark} {p : Mark}

lemma Trace.init (w : ℕ) (l : Tendsto V u atTop) (L r : ℕ → ℕ) :
    Trace w l L r (Fin.elim0 : Fin 0 → Mark) 0 := by
  refine ⟨fun i => Fin.elim0 i,?_⟩
  exact .of_forall fun j => by simp

lemma Trace.add (g : Trace w l L r f k) (z : Ready w l L (seed (root u) (N u r) f) p)
    {m : ℕ} (h : ∀ᶠ j in u,L (V j)^m ≤ p.y j) : Trace w l L r (tack f p) (k+m) := by
  constructor
  · intro i
    cases i using Fin.lastCases with
    | last => rw [past_last,last];exact z
    | cast j => rw [past_prev,prev];exact g.good j
  filter_upwards [g.gain,h] with j h₁ h₂
  rw [Fin.prod_univ_castSucc,last,pow_add]
  simp only [prev]
  exact Nat.mul_le_mul h₁ h₂

lemma Trace.free (g : Trace w l L r f k) (z : Ready w l L (seed (root u) (N u r) f) p) :
    Trace w l L r (tack f p) k := by
  apply g.add z (m:=0)
  filter_upwards [z.row] with j h
  rw [pow_zero]
  exact h.yp

lemma Trace.earn (g : Trace w l L r f k) (z : Ready w l L (seed (root u) (N u r) f) p)
    (h : Paid u V L p) : Trace w l L r (tack f p) (k+1) := by
  apply g.add z (m:=1)
  simpa only [pow_one] using (show ∀ᶠ n in u,L (V n)≤ p.y n from h)

#print axioms Trace.init
#print axioms Trace.add
#print axioms Trace.free
#print axioms Trace.earn
end
end SigmaCargo
