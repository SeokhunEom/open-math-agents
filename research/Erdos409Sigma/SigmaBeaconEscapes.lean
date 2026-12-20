import SigmaBeaconSingle

/-! Two ratios larger than one would force at least one large coordinate and at most one unit coordinate. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}

def Escape (s : ℚ) (x y z : ℂ) :=
  Admissible v s x y z ∧ (1< v x ∨ 1< v y ∨ 1< v z)

theorem no_escape (b : (A+1)*G Q*G R=1)
    (w : (-2*(1+(s:ℂ)))*firstTerm A+1*rootTerm Q+(s:ℂ)*rootTerm R=0)
    (h : Escape v s A Q R) : False := by
  obtain ⟨d,e,f⟩ := factors v b w h.1
  have c : 1< v ((A+1)*G Q*G R) := by
    rw [map_mul,map_mul]
    rcases h.2 with u|u|u
    · exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le (linear_large v u) e) f
    · exact one_lt_mul_of_lt_of_le (one_lt_mul_of_le_of_lt d (u.trans (quadratic_large v u))) f
    exact one_lt_mul_of_le_of_lt (one_le_mul_of_one_le_of_one_le d e) (u.trans (quadratic_large v u))
  rw [b,map_one] at c
  exact lt_irrefl _ c

def Ready (s : ℚ) (p : ℕ) := Nat.Prime p ∧ limit s< p

lemma escape (e : s≠0) (k : 1+s≠0) (g : Ready s p) (l : Ready s q) (m : p≠q)
    (a : v (p:ℂ)< v x) (b : v (q:ℂ)< v y) (c : v z<1) :
    Escape v s x y z := by
  have d := (Nat.coprime_primes g.1 l.1).mpr m
  rcases (nat_small v p).eq_or_lt with t|t
  · have u := t.symm.trans_lt a
    refine ⟨⟨Or.inr (Or.inl ⟨u.ne',c.ne⟩),?_⟩,Or.inl u⟩
    rcases (nat_small v q).eq_or_lt with f|f
    · exact Or.inr ⟨u.ne',(f.symm.trans_lt b).ne',c.ne⟩
    exact Or.inl (units v f l.1 l.2 e k)
  have u := (other v t d).symm.trans_lt b
  exact ⟨⟨Or.inr (Or.inr ⟨u.ne',c.ne⟩),Or.inl (units v t g.1 g.2 e k)⟩,Or.inr (Or.inl u)⟩

#print axioms no_escape
#print axioms escape
end
end SigmaBeacon
