import SigmaIndexBudget

/-! Record just the common transition rules and integer witnesses for each prefix. -/

namespace SigmaTree
noncomputable section
open Filter Finset SigmaProbes SigmaMinor SigmaIndex
open SigmaForecast (Duo)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}


structure Model (I : Type) where
  box : ℕ
  low : ℕ
  mark : I → ℚ
  seed : Duo I
  next : Duo I → Duo I

def Model.ask (M : Model I) (D : ℕ → Duo I) : ℕ → Duo I
  | 0 => M.seed
  | j+1 => M.next (D j)

def Same (D E : ℕ → Duo I) (n : ℕ) := ∀ i< n,D i=E i

variable {D E F : ℕ → Duo I} {M : Model I}
lemma Same.refl (D : ℕ → Duo I) (n : ℕ) : Same D D n := fun _ _ => rfl
lemma Same.symm (v : Same D E n) : Same E D n := fun _ i => (v _ i).symm
lemma Same.trans (v : Same D E n) (w : Same E F n) : Same D F n :=
  fun _ i => (v _ i).trans (w _ i)
lemma Same.shrink (v : Same D E n) (t : j≤ n) : Same D E j :=
  fun i a => v i (a.trans_le t)
lemma Same.succ (v : Same D E n) (u : D n=E n) : Same D E (n+1) := by
  intro j h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with a|a
  · rwa [a]
  exact v _ a
lemma Same.ask (v : Same D E n) (M : Model I) : M.ask D n=M.ask E n := by
  cases n with
  | zero => rfl
  | succ n => rw [Model.ask,Model.ask,v n (Nat.lt_succ_self n)]

variable [Fintype I]

def Fits (e : Duo I) (x : I → ℚ) :=
  (∃ z : ℤ,form e.1 x=z) ∧ ∃ z : ℤ,form e.2 x=z

def keep (D : ℕ → Duo I) (n : ℕ) (x : I → ℚ) := ∀ i< n,Fits (D i) x

def Model.weight (M : Model I) (D : ℕ → Duo I) (n : ℕ) := index M.box (keep D n)

structure Path (M : Model I) (D : ℕ → Duo I) (n : ℕ) : Prop where
  rich : Rich M.box (keep D n)
  good : ∀ j< n, Feasible M.box M.low (keep D j) (D j)
  mark : ∀ j< n,Mark M.mark (D j)
  ask : ∀ j< n,∃ r,Ratio M.low (D j) (M.ask D j) r

#print axioms Same.refl
#print axioms Same.symm
#print axioms Same.trans
#print axioms Same.shrink
#print axioms Same.succ
#print axioms Same.ask
end
end SigmaTree
