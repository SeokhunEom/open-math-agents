import SigmaCrossGrowthHeavy
import SigmaCrossGrowthStretch

/-! A bounded-growth group contains more than N visits to large cofactor products. -/

namespace SigmaCrossGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size)
open SigmaTrackGrowth (length total disjoint saving)
open SigmaCrossSeries (Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r α β γ : ℕ} {V : Finset ℕ}
variable {d e a' q' : ℕ} {U S : Finset ℕ}

abbrev chunk (N M : ℕ) := 256*(2*N)*length M

lemma numerous (s : Chain x) (ns : ∀ i,¬Squarefree (x i)) (p : 3≤N)
    (g : V.card < N) (w : Hits α β N M V)
    (cap : x (b+chunk N M) ≤ N^5) (slope : x (b+chunk N M)<256*x b) :
    ∃ U : Finset ℕ,N<U.card ∧ ∀ j∈U,b≤j ∧ j<b+chunk N M ∧ Heavy α β N x j := by
  let L := length M
  let y (i : ℕ) := x (b+i*L)
  have m : Monotone y := fun _ _ e =>
    s.inc.monotone (Nat.add_le_add_left (Nat.mul_le_mul_right L e) b)
  have z : y 0=x b := by simp [y]
  let S := (range (256*(2*N))).filter fun i => 2*N*(y (i+1)-y i) < y 0
  have c : 2*N≤S.card := by
    by_contra! f
    have a := total m (by omega : 0<2*N) f
    rw [z] at a
    exact slope.not_ge a
  let T := S.filter fun i => ∃ j < L,x (b+i*L+j)∈V
  have t : T.card≤V.card := disjoint (L:=L) (b:=b) s.inc (fun _ e => (mem_filter.mp e).2)
  have u : S\T⊆range (256*(2*N)) := sdiff_subset.trans (filter_subset _ _)
  have r : ∀ i∈S\T,∃ j < L,Heavy α β N x (b+i*L+j) := by
    intro i h
    obtain ⟨j,l⟩ := mem_sdiff.mp h
    obtain ⟨v,f⟩ := mem_filter.mp j
    have a : b+i*L+L=b+(i+1)*L := by rw [Nat.succ_mul,add_assoc b (i*L)]
    have e : x (b+i*L+L)≤N^5 := by
      rw [a]
      exact (m (mem_range.mp v : i+1 ≤ 256*(2*N))).trans cap
    have h' : N*(x (b+i*L+L)-x (b+i*L))<x (b+i*L) := by
      rw [a]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : N≤2*N))
        (f.trans_le (m (Nat.zero_le i)))
    exact (dichotomy s ns p w e h').resolve_left fun g => l (mem_filter.mpr ⟨j,g⟩)
  obtain ⟨U,v,k⟩ := spread r u
  refine ⟨U,?_,k⟩
  rw [v,card_sdiff_of_subset (filter_subset _ _ : T ⊆ S)]
  change N < S.card - T.card
  omega

#print axioms numerous
end
end SigmaCrossGrowth
