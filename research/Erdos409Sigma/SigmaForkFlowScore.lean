import SigmaForkFlowNilpotent

/-! A derivative with nonnegative leading score has the same score as its primitive. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeight.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F} {E : Derivation F K K}
variable {i₁ i₂ i₃ i₄ : F} {r₁ y₁ b₁ x₁ : K}

lemma balance {u : K} (left : Head D o r p w) (right : Head D o (D r) s u)
    (j : 0≤o s) : o p=o s := by
  rcases lt_trichotomy (o p) (o s) with h|h|h
  · exact (lt_irrefl _ (right.lt (left.der_below h))).elim
  · exact h
  · have n : p≠0 := by
      intro e
      rw [e,map_zero] at h
      exact j.not_gt h
    exact (left.der n).score right

lemma flow_score [CharZero F] (e : D (b*r^2)=A*(r*y)) (h : D A=0) (u : A≠0)
    (l : Head D o b i₁ b₁) (p : Head D o r i₂ r₁) (s : Head D o y i₃ y₁)
    (i : 0≤o i₂+o i₃) : o i₁+o i₂=o i₃ := by
  have a := l.mul (p.mul p)
  have c := (constant o h u).mul (p.mul s)
  rw [zero_add,←e] at c
  rw [←sq] at a
  have j := balance a c (by rw [map_add];exact i)
  rw [map_add,map_add,map_add] at j
  linarith

lemma top [CharZero F] (e : D (b*r^2)=A*(r*y)) (h : D A=0) (u : A≠0)
    (l : Head D o b i₁ b₁) (p : Head D o r i₂ r₁) (s : Head D o y i₃ y₁)
    (i : 0<o i₂+o i₃) :
    i₁+(i₂+i₂)=i₂+i₃ ∧ D (b₁*(r₁*r₁))=A*(r₁*y₁) ∧ i₁+(i₂+i₂)≠0 := by
  have q := flow_score e h u l p s i.le
  have n : i₁+(i₂+i₂)≠0 := by
    intro t
    have j := congrArg o t
    rw [map_add,map_add,map_zero] at j
    linarith
  have a := (l.mul (p.mul p)).der n
  rw [←sq,e] at a
  have c := (constant o h u).mul (p.mul s)
  rw [zero_add] at c
  exact ⟨(a.same c).1,(a.same c).2,n⟩

#print axioms balance
#print axioms flow_score
#print axioms top
end
end SigmaForkFlow
