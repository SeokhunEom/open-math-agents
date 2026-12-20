import SigmaParcelLetter

/-! A single natural number encodes a finite initial segment of any sequence of rationals. -/

namespace SigmaParcel
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaLookup (rate rate_top)
open Real (log)
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {n k m j : ℕ} {ε δ C : ℝ}

def code : ℕ → (ℕ → ℚ) → ℕ
  | 0,_ => 0
  | n+1,f => letter (f 0) (code n (fun j => f (j+1)))

def head : ℕ → ℚ × ℕ := Function.invFun fun x : ℚ × ℕ => letter x.1 x.2

lemma split (x : ℚ) (t : ℕ) : head (letter x t)=(x,t) := by
  have i : Function.Injective (fun v : ℚ × ℕ => letter v.1 v.2) := by
    intro p q h
    exact Prod.ext (inject h).1 (inject h).2
  exact Function.leftInverse_invFun i (x,t)

def read : ℕ → ℕ → ℚ
  | 0,k => (head k).1
  | j+1,k => read j (head k).2

lemma exact_at (f : ℕ → ℚ) (p : j< n) : read j (code n f)=f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [read,code,split]
    | succ j =>
      rw [code,read,split]
      exact ih (fun i => f (i+1)) (by omega : j< n)

lemma bill (n : ℕ) (f : ℕ → ℚ) :
    length (code n f) ≤ n*overhead+6*(∑ i∈range n,height (f i)) := by
  induction n generalizing f with
  | zero => simp [code,length]
  | succ n ih =>
    rw [code,sum_range_succ',Nat.cast_succ]
    apply (cost _ _).trans
    linarith only [ih (fun i => f (i+1))]

#print axioms code
#print axioms head
#print axioms split
#print axioms read
#print axioms exact_at
#print axioms bill
end
end SigmaParcel
