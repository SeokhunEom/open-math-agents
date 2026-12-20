import SigmaQuarticMarkNormalize

/-! Every admissible input is caught by one of the two original factors or by a normalized second polynomial. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial
open scoped Classical
variable {u v A T d : ℤ} {F G H B D : ℤ[X]}
local notation "Z₂" => ZMod 2
open Finset
variable {Y N q : ℕ} {K : Type} [Field K]
open SigmaPolyGraph (Mark Separate)
variable {i b r s z k : ℕ} {S : Finset ℕ}

def Extra (Y : ℕ) (u : ℤ) (B D : ℤ[X]) (i : ℕ) :=
  ∃ d : ℤ,d.natAbs≤ Y^6 ∧ Odd d ∧ 0< D.natDegree ∧ Hit Y (twice u d B D) i

lemma prime_scale (h : Odd u) (e : d^2 ∣ u) : Odd d := by
  rw [Int.odd_iff] at h ⊢
  have c : ¬2∣d := fun b => (show ¬2∣u by omega)
    (b.trans ((dvd_pow_self _ (by decide : 2≠0)).trans e))
  omega

theorem classify (l : Line A T u v) (m : Level Y) (a : u.natAbs≤ Y^12)
    (e : row A T u v=D^2*B) (h : Ticket Y u (row A T u v) i) :
    Hit Y B i ∨ Hit Y D i ∨ Extra Y u B D i := by
  obtain ⟨p,q,b,r,j,t,z,_,k,w⟩ := id h
  have u' := a.trans (Nat.pow_le_pow_right m.pos (by decide : 12≤24))
  have f : B ∣ row A T u v := ⟨D^2,e.trans (mul_comm ..)⟩
  have g : D ∣ row A T u v := (dvd_pow_self D (by decide : 2≠0)).trans ⟨B,e⟩
  by_cases n : r^2 ∣ (B.eval (i:ℤ)).natAbs
  · exact .inl (h.hit l.den u' f j t n)
  rw [e,eval_mul,eval_pow] at k
  obtain ⟨d,i',o⟩ := extract j k n
  right
  rcases w with y|⟨c,b',z',s,v',u'',x',t',dv,eq⟩
  · left
    apply h.hit l.den u' g j t
    rw [i']
    exact split_fourth j o y n
  obtain ⟨dc,du⟩ := read_scale o c b' l.den a m.pos
  have dd := positive_deg ((row_survives l u').divides g) j t i'
  have od := prime_scale (decomposition l e dd).1 du
  have ne : d≠0 := by rintro rfl;simp at od
  exact .inr ⟨d,dc,od,dd,second_hit m i' o p q l.den a ne dc v' u'' x' t' dv eq⟩

#print axioms prime_scale
#print axioms classify
end
end SigmaQuarticMark
