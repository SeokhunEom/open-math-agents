import SigmaPinnedLists

/-! A fixed tuple of offsets determines a common line on every three-transition window. -/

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

lemma part_chain (l : Chain N 6 a q) (u : i ≤ 2) : Chain N 3 (part a i) (part q i) := by
  refine ⟨fun j _ => l.1 (i+j) (by omega),fun j _ => l.2 (i+j) (by omega)⟩

lemma run (l : Chain N 6 a q) : Run N 6 q a := by
  refine ⟨?_,l.2⟩
  intro j b
  obtain ⟨a,q,_,_,_,y,x,e⟩ := l.1 j b
  exact ⟨q,a,x,y,e⟩

lemma odd (l : Chain N 6 a q) (p : 3 ≤ N) (b : i ≤ 6) : Odd (q i) := by
  have z := (run l).row i b
  exact z.primeQ.odd_of_ne_two (by have := z.lowQ;omega)

def marks (q : ℕ → ℕ) (z : SigmaPivots.Label) : ℕ :=
  q z.2+if z.1 then 1 else 0

lemma short (l : Chain N 3 a q) (v : 3 ≤ N) : Short N (marks q) := by
  refine ⟨by simp [marks],?_⟩
  rintro ⟨b,j⟩
  obtain ⟨h,p,_,_,_,_,m,g⟩ := l.1 j (by omega)
  have w : q j ≤ N^5 := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans
    ((Nat.le_mul_of_pos_left _ h.pos).trans g)
  have f : N^5 < N^6 := pow_lt_pow_right₀ (by omega : 1 < N) (by decide)
  cases b <;> simp [marks] <;> omega

lemma pins {r : ℕ → ℕ} (u : Offsets 4 H q) (v : Offsets 4 H r) : Pins (marks q) r := by
  intro j
  have w : r j+q 0=q j+r 0 := by
    have := u j (by omega)
    have := v j (by omega)
    omega
  simp [marks]
  linear_combination w

#print axioms part_chain
#print axioms run
#print axioms odd
#print axioms short
#print axioms pins
end
end SigmaPinned
