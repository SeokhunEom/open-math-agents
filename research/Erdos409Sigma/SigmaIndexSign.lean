import SigmaIndexBoth

/-! A shared residue modulo three disambiguates the sign. -/

namespace SigmaIndex
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaMinor
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}
variable {S T : (I → ℚ) → Prop} {u v : I → ℤ} {d g : ℕ} {r t : ℚ}

open SigmaForecast (Duo)
variable {e f b c : Duo I} {L A Q : ℕ}


def Mark (x : I → ℚ) (e : Duo I) := padicNorm 3 (form e.2 x+1)<1

omit [DecidableEq I] in
lemma Mark.opposite (h : Mark x e) (k : Mark x f) :
    form e.2 x ≠ -form f.2 x := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have a := (padicNorm.nonarchimedean (q:=form e.2 x+1)
    (r:=form f.2 x+1)).trans_lt (max_lt h k)
  intro v
  rw [v,show -form f.2 x+1+(form f.2 x+1)=((2:ℕ):ℚ) by ring] at a
  exact (by decide : ¬3∣2) ((padicNorm.nat_lt_one_iff _).mp a)

omit [DecidableEq I] in
lemma Mark.ne (h : Mark x e) : form e.2 x≠0 :=
  fun t => h.opposite h (by rw [t,neg_zero])

def key (r : ℚ) := (r.num.natAbs,r.den)

lemma sign (h : key r=key t) : r=t ∨ r= -t := by
  obtain ⟨a,b⟩ := Prod.mk.inj h
  rw [←Rat.num_div_den r,←Rat.num_div_den t,b]
  rcases (Int.natAbs_eq_natAbs_iff.mp a) with d|d
  · exact .inl (by rw [d])
  exact .inr (by rw [d,Int.cast_neg,neg_div])

#print axioms Mark.opposite
#print axioms Mark.ne
#print axioms sign
end
end SigmaIndex
