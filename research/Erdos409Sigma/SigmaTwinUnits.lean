import SigmaTwinRead

/-! At an odd sample, a unit slope gives an even contact and integral leading coefficient at two. -/

namespace SigmaTwin
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaTurning (Before nextVal state)
open SigmaDyadic (Edge Transfer)
variable {P Q T : ℚ[X]} {m n v w x : ℚ} {q r a b s t : ℤ}

lemma unit_origin (h : Edge P Q q r a m) (u : UnitAt m) : Small (origin q r m) := by
  obtain ⟨i,j,o,p,g⟩ := u
  have t : 2 ∣ i*q-j*r := by
    have x := o.mul h.left
    have y := p.mul h.right
    rw [Int.odd_iff] at x y
    omega
  obtain ⟨b,f⟩ := t
  refine ⟨b,i,o,?_⟩
  have z := congrArg (Int.cast (R:=ℚ)) f
  push_cast at z
  unfold origin
  rw [mul_sub,←g,mul_assoc (j:ℚ) m ((r:ℚ)/m),mul_div_cancel₀ _ h.map.2.2.2.1]
  linear_combination z+q*g

lemma unit_lead (h : Edge P Q q r a m) (u : UnitAt m) : Good (P.coeff 2) := by
  obtain ⟨i,j,o,p,g⟩ := u
  obtain ⟨x,z,y,b,_⟩ := h.profile (u:=i) (v:=j)
    ⟨SigmaDyadic.odd_ne o,SigmaDyadic.odd_ne p,.inl o,(mul_comm ..).trans g⟩
  apply good_of (a:=x*i^2) ((p.mul y.unit).pow (n:=2))
  push_cast
  rw [mul_comm]
  exact b

lemma unit_num (h : Odd m.num ∧ Odd (m.den:ℤ)) : UnitAt m := by
  refine ⟨m.num,m.den,h.1,h.2,?_⟩
  push_cast
  exact Rat.den_mul_eq_num m

#print axioms unit_origin
#print axioms unit_lead
#print axioms unit_num
end
end SigmaTwin
