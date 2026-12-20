import SigmaTreeShorten

/-! A divergence doubles the index, making continuations within a dyadic class unique. -/

namespace SigmaTree
noncomputable section
open Filter Finset SigmaProbes SigmaMinor SigmaIndex
open SigmaForecast (Duo)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}
variable {D E F : ℕ → Duo I} {M : Model I}
variable [Fintype I]

def Model.score (M : Model I) (D : ℕ → Duo I) (n : ℕ) := Nat.log 2 (M.weight D n)

lemma branch (v : Path M D n) (w : Path M E m) (h : Same D E j)
    (s : j< n) (t : j< m) (d : D j≠E j) : 2*M.weight D j ≤ M.weight D (j+1) := by
  have y := w.good j t
  rw [←h.keep_eq] at y
  exact SigmaIndex.split (v.take s.le).rich (v.take s).rich (trunc D (Nat.le_succ _)) (both D j)
    (v.mark _ s) (w.mark _ t) (v.good _ s) y (pair v w h s t) d

lemma Path.agree (v : Path M D n) (w : Path M E m)
    (h : Same D E j) (s : j≤ n) (t : M.score D n≤ M.score D j)
    (a : i≤ n) (b : i≤ m) : Same D E i := by
  induction i with
  | zero => exact fun k u => (Nat.not_lt_zero _ u).elim
  | succ k ih =>
    have r := ih (Nat.le_of_succ_le a) (Nat.le_of_succ_le b)
    apply r.succ
    by_cases q : k< j
    · exact h k q
    by_contra no
    have f := (branch v w r a b no).trans (v.inc a)
    have g := Nat.mul_le_mul_left 2 ((v.take (show k≤ n by omega)).inc (not_lt.mp q))
    have y : 2^(Nat.log 2 (M.weight D j)+1) ≤ M.weight D n := by
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2
        (v.take s).limit.1.ne')).trans (g.trans f)
    exact (Nat.not_succ_le_self (M.score D j))
      ((Nat.le_log_of_pow_le (by decide : 1<2) y).trans t)

#print axioms branch
#print axioms Path.agree
end
end SigmaTree
