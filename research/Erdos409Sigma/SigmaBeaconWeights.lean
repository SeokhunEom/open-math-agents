import SigmaBeaconValuation

/-! A size cutoff depending only on the fixed slope makes the three coefficients units. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}

def cut (t : ℚ) := t.num.natAbs + t.den

def limit (s : ℚ) := 3 + cut (-2*(1+s)) + cut s

lemma unit (h : v (p:ℂ)<1) (b : Nat.Prime p) (m : cut s< p) (e : s≠0) :
    v (s:ℂ)=1 := by
  unfold cut at m
  have l := preserves v h (m:=s.num) (b.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr e)) (by omega)))
  have r := other v h (q:=s.den) (b.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt s.den_pos (by omega)))
  rw [Rat.cast_def,v.map_div,l,r,div_one]

def Units (s : ℚ) := v 3=1 ∧ v (-2*(1+(s:ℂ)))=1 ∧ v (s:ℂ)=1

lemma units (h : v (p:ℂ)<1) (b : Nat.Prime p) (m : limit s< p) (e : s≠0) (k : 1+s≠0) :
    Units v s := by
  unfold limit at m
  have t := other v h (q:=3) (b.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have l := unit v h b (s:=-2*(1+s)) (by omega) (mul_ne_zero (by norm_num) k)
  exact ⟨by simpa using t,by simpa using l,unit v h b (by omega) e⟩

#print axioms unit
#print axioms units
end
end SigmaBeacon
