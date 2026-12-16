import SigmaSparseScales

/-! There are sublinearly many combinations of occupied strips, candidate moduli and input residues. -/

namespace SigmaLabels
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
variable {e t B D H k m n C : ℕ} {A : ℕ → ℕ}
variable {u : Ultrafilter ℕ} {N x p : ℕ → ℕ} {l : Tendsto N u atTop}

lemma count (s : Sizes e t n C) (a : 0<n) (k' : k < scale e t n) :
    k*((C*n/Nat.nthRoot e n+1)*base e t n)<n := by
  let h := Nat.nthRoot e n
  let j := scale e t n
  let d := base e t n
  have v : 1<j := s.large
  have cp : C≤j := s.cap
  have f : 0<d := pow_pos (Nat.zero_lt_of_lt v) _
  have y : (C*n/h+1)*h ≤ (C+1)*n := by
    rw [Nat.succ_mul,Nat.succ_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) s.small
  have z : k*(C+1)<j^4 := by
    calc
      _ ≤ j*(j+1) := Nat.mul_le_mul k'.le (Nat.succ_le_succ cp)
      _ ≤ j^3 := by rw [pow_succ' j 2]; exact Nat.mul_le_mul_left _ (by nlinarith)
      _ < j^4 := Nat.pow_lt_pow_right v (by decide)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le h)
  calc
    _ = ((C*n/h+1)*h)*(k*d) := by unfold d h; ring
    _ ≤ ((C+1)*n)*(k*d) := Nat.mul_le_mul_right _ y
    _ = (k*(C+1))*(n*d) := by ring
    _ < j^4*(n*d) := Nat.mul_lt_mul_of_pos_right z (Nat.mul_pos a f)
    _ = n*(d*j^4) := by ring
    _ ≤ n*h := Nat.mul_le_mul_left _ s.lower

lemma bins (h : 0<e) (a : SigmaEnvelope.Cap A)
    (w : ∀ᶠ i in u,x i≤ A (N i)*N i) : Few u N (bin e N x) := by
  let L := fun n => ({n} : Finset ℕ) ×ˢ range (A n*n/Nat.nthRoot e n+1)
  apply Few.of_list (L:=L)
  · filter_upwards [w] with i f
    exact mem_product.mpr ⟨mem_singleton_self _,mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right f))⟩
  intro k
  filter_upwards [sizes h (by decide : 0<1) a,(eventually_gt_atTop 0).and ((rises h 1).eventually (eventually_gt_atTop k))] with n g z
  have c := count g z.1 z.2
  simp only [L,card_product,card_singleton,one_mul,card_range]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (show 0<base e 1 n by
    exact pow_pos (Nat.zero_lt_of_lt g.large) _))) c

lemma inputs {S : ℕ → Finset ℕ} (l : Tendsto N u atTop) (h : 0<e) (v : 0<t)
    (a : SigmaEnvelope.Cap A) (w : ∀ᶠ i in u,x i≤ A (N i)*N i)
    (g : ∀ᶠ n in atTop,SigmaLinear.Batch (S n) (base e t n) m)
    (b : ∀ᶠ i in u,p i∈S (N i)) : Few u N (part (bin e N x) p x) := by
  let L := fun n => (({n} : Finset ℕ) ×ˢ range (A n*n/Nat.nthRoot e n+1)) ×ˢ
    (S n ×ˢ range (2^m*base e t n))
  apply Few.of_list (L:=L)
  · filter_upwards [w,b,l.eventually g] with i f y z
    obtain ⟨r,_,k⟩ := z.2 _ y
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_singleton_self _,mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right f))⟩,mem_product.mpr
      ⟨y,mem_range.mpr ((Nat.mod_lt _ r.pos).trans_le k)⟩⟩
  intro k
  filter_upwards [sizes h v a,g,eventually_gt_atTop 0,(rises h t).eventually
    (eventually_gt_atTop (k*m*2^m))] with n s f q y
  simp only [L,card_product,card_singleton,one_mul,card_range,f.1]
  convert count s q y using 1
  ring

#print axioms count
#print axioms bins
#print axioms inputs
end
end SigmaLabels
