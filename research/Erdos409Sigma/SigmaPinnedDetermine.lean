import SigmaPinnedBases

/-! The first base and two prescribed offsets fix the first cofactor and the next one. -/

namespace SigmaPinned
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame Run Record start finish total Cubic)
open SigmaRigidPaths (Matches Rigid Seen charts invLine inverse Nonlinear)
variable {N K i j h : ℕ} {Z : ℕ → Frame} {q a : ℕ → ℕ}
variable {f : Frame} {F G : ℚ[X]} {c : ℚ}
variable {H : ℕ → ℤ}
open SigmaSieve (Chain)
open SigmaPivots (Marks Short Pins)
open SigmaAtlas (Bidegree ZeroAt Residues)
open SigmaRigidPaths (OnAny Three)
variable {L : Finset (ℕ → Frame)} {J : Finset (ℕ × ℕ)} {D : Finset (Polynomial (ℤ[X]))}

lemma unique {b r : ℕ → ℕ} (h : Chain N 6 a q) (g : Chain N 6 b r)
    (u : Offsets 6 H q) (v : Offsets 6 H r) (l : q 0=r 0) : a 0=b 0 ∧ a 1=b 1 := by
  have e (i : ℕ) (t : i ≤ 6) : q i=r i := by
    have := u i t
    have := v i t
    omega
  obtain ⟨_,_,_,_,_,_,x,w⟩ := h.1 0 (by decide)
  obtain ⟨_,p,_,_,s,_,y,_⟩ := h.1 1 (by decide)
  obtain ⟨_,f,_,_,m,_,z,_⟩ := h.1 2 (by decide)
  have i := (g.1 0 (by decide)).2.2.2.2.2.2.2
  have j := g.2 0 (by decide)
  have k := g.2 1 (by decide)
  norm_num at j k
  rw [←l] at i
  rw [←l,←e 1 (by decide)] at j
  rw [←e 1 (by decide),←e 2 (by decide)] at k
  have same := SigmaShape.recover_unique x y z p s f m w i
    (h.2 0 (by decide)) (h.2 1 (by decide)) j k
  refine ⟨same,?_⟩
  have t := h.2 0 (by decide)
  rw [same,←j] at t
  exact Nat.eq_of_mul_eq_mul_right (pow_pos p.pos 2) (Nat.add_right_cancel t)

#print axioms unique
end
end SigmaPinned
