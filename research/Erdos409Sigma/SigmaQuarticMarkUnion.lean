import SigmaQuarticMarkClassify

/-! Count normalized branches, allowing all possible signs and divisors of the line denominator. -/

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

lemma extras (l : Line A T u v) (m : Level Y) (a : u.natAbs≤ Y^12) (b : v.natAbs≤ Y^12)
    (e : row A T u v=D^2*B) (h : ∀ i∈S,Extra Y u B D i) :
    S.card≤(2*Y^6+1)*(Y^6*(Y^6+1)) := by
  let R := Icc (-(Y^6:ℕ):ℤ) (Y^6:ℕ)
  let U (d : ℤ) := S.filter fun i => Odd d ∧ 0< D.natDegree ∧ Hit Y (twice u d B D) i
  have c : S⊆R.biUnion U := by
    intro i hi
    obtain ⟨d,p,r⟩ := h i hi
    have k : d∈R := by
      rw [show R=Icc _ _ from rfl,mem_Icc]
      omega
    exact mem_biUnion.mpr ⟨d,k,mem_filter.mpr ⟨hi,r⟩⟩
  have t : R.card=2*Y^6+1 := by unfold R;rw [Int.card_Icc];omega
  rw [←t]
  refine (card_le_card c).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro d hd
  by_cases empty : (U d).Nonempty
  · obtain ⟨i,j⟩ := empty
    obtain ⟨_,z,p,_⟩ := mem_filter.mp j
    have k : d.natAbs≤ Y^6 := by
      rw [show R=Icc _ _ from rfl,mem_Icc] at hd
      omega
    have f := Nat.pow_le_pow_right m.pos (by decide : 12≤24)
    have r := good_twice l e p (a.trans f) (b.trans f)
      (k.trans (Nat.pow_le_pow_right m.pos (by decide))) (by rintro rfl;simp at z)
    exact hits m r (separated l e p z) (second_deg (decomposition l e p).2.2.1)
      (fun _ w => (mem_filter.mp w).2.2.2)
  simp [not_nonempty_iff_eq_empty.mp empty]

lemma save (m : Level Y) : Y^6*(Y^6+1)+Y^6*(Y^6+1)+(2*Y^6+1)*(Y^6*(Y^6+1)) ≤ Y^20 := by
  have i : 5≤ Y := m.high
  have o : 1≤ Y^6 := Nat.one_le_pow 6 Y m.pos
  calc
    _ = (2*Y^6+3)*Y^6*(Y^6+1) := by ring
    _ ≤ (5*Y^6)*Y^6*(2*Y^6) := by gcongr <;> omega
    _ = 10*Y^18 := by ring
    _ ≤ Y^2*Y^18 := by gcongr;nlinarith
    _ = Y^20 := by ring

#print axioms extras
#print axioms save
end
end SigmaQuarticMark
