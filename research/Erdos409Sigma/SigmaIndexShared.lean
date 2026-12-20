import SigmaIndexAlternatives

/-! Guards exclude the small prime factors of every sibling multiplier. -/

namespace SigmaIndex
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaMinor
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}
variable {S T : (I → ℚ) → Prop} {u v : I → ℤ} {d g : ℕ} {r t : ℚ}

open SigmaForecast (Duo)
variable {e f b c : Duo I} {L A Q : ℕ}


def Shared (k : ℕ) (e f : Duo I) :=
  ∀ p : ℕ,p.Prime → p<2^k → ∃ x,
    padicNorm p (form e.2 x)=1 ∧ padicNorm p (form f.2 x)=1

omit [DecidableEq I] in
theorem Ratio.rough (h : Ratio L e f r) (t : Shared k e f) :
    Rough k r.num.natAbs ∧ Rough k r.den := by
  have a (p : ℕ) (b : p.Prime) (y : p<2^k) : ¬p∣r.num.natAbs ∧ ¬p∣r.den := by
    have : Fact p.Prime := ⟨b⟩
    obtain ⟨x,g,w⟩ := t p b y
    rw [(h.eval x).1,padicNorm.mul,w,mul_one] at g
    exact unit g
  exact ⟨fun p b y => (a p b y).1,fun p b y => (a p b y).2⟩

theorem alternatives {U : Finset (Duo I)}
    (s : Rich B S) (t : Rich B T) (v : ∀ z,T z → S z) (m : Both e T)
    (a : ∀ f∈U,Mark x f ∧ Feasible B L S f ∧ Shared k e f ∧ ∃ r,Ratio L e f r) :
    U.card ≤ (options k (index B T/index B S)).card^2 := by
  have y : index B T/index B S ≠0 := by
    rw [ne_eq]
    apply Nat.ne_of_gt
    exact Nat.div_pos (Nat.le_of_dvd (limits t).1 (mono B v)) (limits s).1
  choose! r g using fun f h => (a f h).2.2.2
  rw [sq,←Finset.card_product]
  apply card_le_card_of_injOn (fun f => key (r f))
  · intro f h
    obtain ⟨_,w,c,_⟩ := a f h
    have i := (g f h).divides s v m w
    have b := (g f h).rough c
    exact mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨i.1,y⟩,b.1⟩,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨i.2,y⟩,b.2⟩⟩
  exact fun i h j w => same (g i h) (g j w) (a i h).1 (a j w).1

#print axioms Ratio.rough
#print axioms alternatives
end
end SigmaIndex
