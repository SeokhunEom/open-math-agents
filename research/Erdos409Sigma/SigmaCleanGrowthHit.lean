import SigmaCleanSeriesCenter

/-! Slow orbit blocks must contain a state on the exceptional list. -/

namespace SigmaCleanGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size)
open SigmaTrackGrowth (length total disjoint saving)
open SigmaCleanSeries (Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r α β γ : ℕ} {V : Finset ℕ}

def Hits (α β : ℕ) (N M : ℕ) (V : Finset ℕ) :=
  ∀ a q,Good α β N M a q → ∃ j ≤ 4*M+4,a j*q j^2∈V

lemma hit (l : 3*α < 2*β) (s : Chain x) (ns : ∀ i,¬Squarefree (x i)) (p : 3 ≤ N)
    (w : Hits α β N M V) (cap : x (b+length M)^β ≤ N^(3*β+α))
    (slow : N*(x (b+length M)-x b)< x b) :
    ∃ j < length M,x (b+j)∈V := by
  have g : x (b+length M) ≤ N^5 := by
    apply (Nat.pow_le_pow_iff_left (by omega : β≠0)).mp
    rw [←pow_mul]
    exact cap.trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨a,q,h,k,z⟩ := SigmaSupercubic.short_chain (L:=4*M+4) (b:=b)
    p s.inc s.gt s.edge s.allowed ns g slow
  have c : Good α β N M a q := by
    refine ⟨⟨h,k⟩,?_⟩
    intro i t
    obtain ⟨_,_,_,_,_,d,e,_⟩ := h _ t
    unfold SigmaThick.scope
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < N) β)
    rw [←pow_add,show 2*β+α+β=3*β+α by omega]
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e.le β)).trans
    rw [←mul_pow,mul_assoc,←sq]
    rw [←z i t]
    exact (Nat.pow_le_pow_left (s.inc.monotone (by unfold length;omega : b+i≤b+length M)) _).trans cap
  obtain ⟨i,a,r⟩ := w _ _ c
  exact ⟨i,by unfold length;omega,by rw [z i a];exact r⟩

theorem jump (w₀ : 3*α<2*β) (s : Chain x) (ns : ∀ i,¬Squarefree (x i)) (p : 3 ≤ N)
    (g : V.card < N) (w : Hits α β N M V)
    (a : b+256*N*length M ≤ j) (c : x j^β ≤ N^(3*β+α)) :
    256*x b ≤ x j := by
  let L := length M
  let y (i : ℕ) := x (b+i*L)
  have m : Monotone y := fun _ _ e =>
    s.inc.monotone (Nat.add_le_add_left (Nat.mul_le_mul_right L e) b)
  have r : y (256*N) ≤ x j := s.inc.monotone a
  have z : y 0=x b := by simp [y]
  rw [←z]
  apply le_trans _ r
  apply total m (by omega)
  apply lt_of_le_of_lt _ g
  apply disjoint (L:=L) (b:=b) s.inc
  intro i h
  obtain ⟨u,f⟩ := mem_filter.mp h
  have k := mem_range.mp u
  have e : b+i*L+length M=b+(i+1)*L := by rw [Nat.succ_mul,add_assoc b (i*L)]
  apply hit w₀ s ns p w
  · rw [e]
    exact (Nat.pow_le_pow_left ((m k).trans r) _).trans c
  rw [e]
  exact f.trans_le (m (Nat.zero_le i))

#print axioms hit
#print axioms jump
end
end SigmaCleanGrowth
