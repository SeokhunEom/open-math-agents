import SigmaIndexRatio
import SigmaIndexSign

/-! Each alternative determines a distinct pair of divisors. -/

namespace SigmaIndex
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaMinor
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}
variable {S T : (I → ℚ) → Prop} {u v : I → ℤ} {d g : ℕ} {r t : ℚ}

open SigmaForecast (Duo)
variable {e f b c : Duo I} {L A Q : ℕ}


def Both (e : Duo I) (S : (I → ℚ) → Prop) := Integral e.1 S ∧ Integral e.2 S

def View (L : ℕ) (f : Duo I) (x : I → ℚ) :=
  ∃ a q : ℕ,a.Prime ∧ q.Prime ∧ L< a ∧ L< q ∧ form f.1 x=a ∧ form f.2 x=q

def Feasible (B L : ℕ) (S : (I → ℚ) → Prop) (f : Duo I) :=
  ∃ x,Bounded B x ∧ S x ∧ View L f x

omit [DecidableEq I] in
theorem same (h : Ratio L e f r) (w : Ratio L e b t)
    (m : Mark x f) (y : Mark x b) (c : key r=key t) : f=b := by
  rcases sign c with a|a
  · subst t
    exact Prod.ext (h.lin.trans w.lin.symm)
      (h.inv.root.trans w.inv.root.symm)
  have z := (h.inv.eval x).1
  rw [a,inv_neg,neg_mul,←(w.inv.eval x).1] at z
  exact (m.opposite y z).elim

lemma Ratio.divides (h : Ratio L e f r)
    (s : Rich B S) (v : ∀ x,T x → S x) (m : Both e T) (w : Feasible B L S f) :
    r.num.natAbs ∣ index B T/index B S ∧ r.den ∣ index B T/index B S := by
  obtain ⟨x,b,o,a,q,y,z,g,d,r₁,r₂⟩ := w
  exact ⟨SigmaIndex.top h.good y g v s b o m.1 ((h.eval x).2.symm.trans r₁),
    bottom h.good z d v s b o m.2 (by rw [(h.eval x).1,r₂])⟩

#print axioms same
#print axioms Ratio.divides
end
end SigmaIndex
