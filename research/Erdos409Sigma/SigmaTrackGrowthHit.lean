import SigmaTrackGrowthNarrow

/-! A slow block below the height cap encounters one of the exceptional states. -/

namespace SigmaTrackGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r : ℕ} {V : Finset ℕ}

abbrev length (M : ℕ) := 4*M+6

def Hits (N M : ℕ) (V : Finset ℕ) :=
  ∀ a q,Good N M a q → ∃ j ≤ 4*M+4,a j*q j^2∈V

lemma hit (s : Chain x) (ns : ∀ i,¬Squarefree (x i)) (p : 3 ≤ N)
    (w : Hits N M V) (cap : x (b+length M)^9 ≤ N^28)
    (slow : N*(x (b+length M)-x b)< x b) :
    ∃ j < length M,x (b+j)∈V := by
  have g : x (b+length M) ≤ N^5 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 9≠0)).mp
    rw [←pow_mul]
    exact cap.trans (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨a,q,h,k,z⟩ := SigmaSupercubic.short_chain (L:=4*M+4) (b:=b)
    p s.inc s.gt s.edge s.allowed ns g slow
  have c : Good N M a q := by
    refine ⟨⟨h,k⟩,?_⟩
    intro i t
    obtain ⟨_,_,_,_,_,d,e,_⟩ := h _ t
    apply narrow (by omega) _ d e
    rw [←z i t]
    exact (Nat.pow_le_pow_left (s.inc.monotone (by unfold length;omega : b+i≤b+length M)) _).trans cap
  obtain ⟨i,a,r⟩ := w _ _ c
  exact ⟨i,by unfold length;omega,by rw [z i a];exact r⟩

#print axioms hit
end
end SigmaTrackGrowth
