import SigmaPinnedUnion

/-! Six fixed offsets give a uniform power saving for the number of possible first square bases. -/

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

lemma cost {a b c : ℕ} (j : a^48 ≤ N^47) (l : b^15 ≤ N)
    (h : c ≤ 3*(a+2*b)) (v : 9^96 ≤ N) : c^96 ≤ N^95 := by
  have w : 1 ≤ N := le_trans (by decide) v
  have d : b^48 ≤ N^47 := by
    have p : b ≤ N := (Nat.le_self_pow (by decide : (15:ℕ) ≠ 0) _).trans l
    rw [show (48:ℕ)=15+33 by decide,pow_add]
    exact (Nat.mul_le_mul l (Nat.pow_le_pow_left p 33)).trans (by
      rw [←pow_succ']
      exact Nat.pow_le_pow_right w (by decide))
  have r : (max a b)^48 ≤ N^47 := by
    rcases le_total a b with e|e
    · rwa [max_eq_right e]
    rwa [max_eq_left e]
  have s := Nat.pow_le_pow_left r 2
  rw [←pow_mul,←pow_mul] at s
  apply (Nat.pow_le_pow_left (show c ≤ 9*max a b by omega) 96).trans
  rw [mul_pow]
  exact (Nat.mul_le_mul v s).trans (by rw [←pow_succ'])

theorem bases : ∀ᶠ N : ℕ in atTop,∀ H : ℕ → ℤ,∃ S : Finset ℕ,
    S.card^96 ≤ N^95 ∧ ∀ a q, Chain N 6 a q → Offsets 6 H q → q 0 ∈ S := by
  obtain ⟨n,u⟩ := curves
  filter_upwards [u,SigmaRigidPaths.family 4 5 n (by decide) (by decide),
    eventually_ge_atTop 3,eventually_ge_atTop (3^(12*5)),eventually_ge_atTop (9^96)]
    with N a f p b v
  intro H
  obtain ⟨D,l,e,r⟩ := a H
  obtain ⟨_,J,L,_,j,g,_,t⟩ := f D ((Nat.pow_le_pow_left l _).trans b) e
  obtain ⟨S,k,w⟩ := cover p t r
  exact ⟨S,cost j g k v,w⟩

#print axioms cost
#print axioms bases
end
end SigmaPinned
