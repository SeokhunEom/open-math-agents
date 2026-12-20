import SigmaQuarticMarkExtract

/-! A prime cofactor forces the scaling divisor to have at most half the exponent budget of the line denominator. -/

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

def Repeat (Y r b : ℕ) :=
  r^2∣b ∨ (b.Prime ∧ Y^24< b ∧
    ∃ z s : ℕ, 0< z ∧ z ≤ (Y^24)^12 ∧ s.Prime ∧ Y^24< s ∧ s^2∣z ∧
      z+1=(b+1)*(r^2+r+1))

def Ticket (Y : ℕ) (u : ℤ) (F : ℤ[X]) (i : ℕ) :=
  0< i ∧ i≤ Y^30 ∧ ∃ b r : ℕ, r.Prime ∧ Y^24< r ∧ 0< b ∧ b*r^2 ≤ (Y^24)^8 ∧
    u*(b:ℤ)*r^2=F.eval (i:ℤ) ∧ Repeat Y r b

lemma Ticket.size (h : Ticket Y u F i) (a : 0< u) (c : u.natAbs≤ Y^24) :
    0<(F.eval (i:ℤ)).natAbs ∧ (F.eval (i:ℤ)).natAbs ≤ (Y^24)^16 := by
  obtain ⟨_,_,b,r,p,_,z,w,e,_⟩ := h
  rw [←e,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul,
    Int.natAbs_natCast,mul_assoc]
  have v := Int.natAbs_pos.mpr a.ne'
  refine ⟨Nat.mul_pos v (Nat.mul_pos z (pow_pos p.pos _)),?_⟩
  apply (Nat.mul_le_mul c w).trans
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (v.trans_le c) (by decide)

lemma Ticket.hit (h : Ticket Y u F i) (a : 0< u) (c : u.natAbs≤ Y^24)
    (d : G ∣ F) (p : r.Prime) (l : Y^24< r) (q : r^2 ∣ (G.eval (i:ℤ)).natAbs) :
    Hit Y G i := by
  have ⟨m,b⟩ := h.size a c
  have t := Int.natAbs_dvd_natAbs.mpr (eval_dvd (x:=(i:ℤ)) d)
  exact ⟨h.1,h.2.1,(Nat.le_of_dvd m t).trans b,Int.natAbs_ne_zero.mp
    (fun e => m.ne' (zero_dvd_iff.mp (e ▸ t))),r,p,l,q⟩

lemma read_scale (e : u*(b:ℤ)=d^2*v) (p : b.Prime) (b' : Y^24< b)
    (a : 0< u) (c : u.natAbs≤ Y^12) (y : 0< Y) :
    d.natAbs≤ Y^6 ∧ d^2∣u := by
  have g := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at g
  have n := Int.natAbs_pos.mpr a.ne'
  have w := square_cancel p ⟨v.natAbs,g⟩ n
    ((c.trans (Nat.pow_le_pow_right y (by decide : 12≤24))).trans_lt b')
  refine ⟨?_,Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_pow];exact w)⟩
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
  rw [←pow_mul]
  exact (Nat.le_of_dvd n w).trans c

#print axioms Ticket.size
#print axioms Ticket.hit
#print axioms read_scale
end
end SigmaQuarticMark
