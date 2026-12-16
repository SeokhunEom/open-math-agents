import SigmaPowerBack

/-! For some fixed positive excess over cubic height there is a single power saving list of initial pairs for all six-transition chains. -/

namespace SigmaPowerStarts
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaPairTarget (unique_pair)
open SigmaPowerFamily (Family Bound)
variable {d m N X T b k i j L : ℕ} {a q r c : ℕ → ℕ}
variable {Q A : ℕ → ℕ → ℕ} {S : Finset ℕ}

theorem initial (p : 0<d) (t : ∀ m≥T, ∀ b, 0<b → b^d≤ m → Bound b 1 m) :
    ∀ᶠ N : ℕ in atTop,
      (prev N d 0).card^(160*d+16) ≤ N^(160*d+15) := by
  have y := fourth p t
  have z := down (j:=3) (by decide) y
  have u := down (j:=2) (by decide) z
  have v := down (j:=1) (by decide) u
  have w := prev_bound (j:=0) v
  rw [show 2*(2*(2*(2*(10*d)+1)+1)+1)+1=160*d+15 by omega] at w
  exact w

theorem starts : ∃ e k M : ℕ,0<e ∧ 0<k ∧ ∀ N≥M,
    ∃ U : Finset (ℕ × ℕ), U.card^(k+1)≤N^k ∧
    ∀ a q : ℕ → ℕ,Chain N 6 a q → (a 0*q 0^2)^e≤N^(3*e+1) → (q 0,a 0)∈U := by
  obtain ⟨d,T,p,t⟩ := SigmaPowerFamily.uniform 1
  obtain ⟨M,b⟩ := eventually_atTop.mp (initial p t)
  exact ⟨20*d,160*d+15,M,by omega,by omega,fun N h =>
    ⟨_,b N h,fun _ _ w y => prev_mem w y (by decide : 0<6)⟩⟩

#print axioms initial
#print axioms starts
end
end SigmaPowerStarts
