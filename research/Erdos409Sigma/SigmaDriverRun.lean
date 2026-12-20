import SigmaTreeEncode

/-! A realized path carries the true primes and tensor relations. -/

namespace SigmaDriver
noncomputable section
open Filter Finset SigmaProbes SigmaMinor SigmaIndex
open SigmaTree
open SigmaForecast (Duo readAt)
open SigmaPad (Guard)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}
variable {D E F : ℕ → Duo I} {M : Model I}
variable [Fintype I]
variable {W : (Cube I → ℚ) → Prop} {o x y : I → ℚ} {A Q : ℕ → ℕ} {e f : Duo I}
variable {p : ℕ} [Fact p.Prime]

def Large (L a q : ℕ) :=
  a.Prime ∧ q.Prime ∧ L< a ∧ L< q ∧ q%3=2

def Edge (W : (Cube I → ℚ) → Prop) (o : I → ℚ) (a b : Duo I) :=
  W (equation o a.1 a.2 b.1 b.2)

structure Run (M : Model I) (W : (Cube I → ℚ) → Prop) (o x : I → ℚ)
    (A Q : ℕ → ℕ) (D : ℕ → Duo I) (n : ℕ) : Prop where
  first : D 0=M.seed
  read : ∀ i< n,readAt (D i) x (A i) (Q i)
  big : ∀ i< n,Large M.low (A i) (Q i)
  step : ∀ i,i+1< n → Edge W o (D i) (D (i+1))
  ask : ∀ i< n,∃ r,Ratio M.low (D i) (M.ask D i) r

lemma fits (w : readAt e x a b) : Fits e x :=
  ⟨⟨a,by rw [Int.cast_natCast,w.1]⟩,b,by rw [Int.cast_natCast,w.2]⟩

lemma Run.keep (r : Run M W o x A Q D n) : SigmaTree.keep D n x :=
  fun i h => fits (r.read i h)

lemma run_one (e : readAt M.seed x (A 0) (Q 0)) (h : Large M.low (A 0) (Q 0)) :
    Run M W o x A Q (fun _ => M.seed) 1 where
  first := rfl
  read i b := by rwa [show i=0 by omega]
  big i b := by rwa [show i=0 by omega]
  step _ h := by omega
  ask i u := by
    rw [show i=0 by omega]
    exact ⟨_,Ratio.refl _ _⟩

#print axioms fits
#print axioms Run.keep
#print axioms run_one
end
end SigmaDriver
