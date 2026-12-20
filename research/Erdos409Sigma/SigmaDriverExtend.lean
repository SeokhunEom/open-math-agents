import SigmaDriverRun

/-! Appending the next pair only needs the encoded prefix. -/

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

def extend (D : ℕ → Duo I) (n : ℕ) (f : Duo I) (j : ℕ) :=
  if j=n then f else D j

theorem Run.more (r : Run M W o x A Q D (n+1)) (h : Same D E (n+1))
    (v : readAt f x (A (n+1)) (Q (n+1))) (b : Large M.low (A (n+1)) (Q (n+1)))
    (a : Edge W o (E n) f) (u : ∃ t,Ratio M.low f (M.next (E n)) t) :
    Run M W o x A Q (extend E (n+1) f) (n+2) := by
  have j : Same D (extend E (n+1) f) (n+1) :=
    fun _ s => by rw [extend,ite_eq_right s.ne,h _ s]
  have e : extend E (n+1) f (n+1)=f := by simp [extend]
  have d : extend E (n+1) f n=E n := by simp [extend]
  refine ⟨(j 0 (Nat.zero_lt_succ _)).symm.trans r.first,?_,?_,?_,?_⟩
  · intro i t
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with w|w
    · rwa [w,e]
    rw [←j _ w];exact r.read i w
  · intro i t
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with w|w
    · rwa [w]
    exact r.big _ w
  · intro i t
    by_cases w : i=n
    · rwa [w,d,e]
    rw [←j i (by omega),←j (i+1) (by omega)]
    exact r.step _ (by omega)
  intro i t
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with w|w
  · rwa [w,e,Model.ask,d]
  rw [←j _ w,←(j.shrink w.le).ask M]
  exact r.ask i w

#print axioms Run.more
end
end SigmaDriver
