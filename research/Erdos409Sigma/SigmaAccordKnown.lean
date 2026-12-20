import SigmaAccordCapture

/-! Knowing the product of two distinct squared primes now suffices to recover both. -/

namespace SigmaAccord
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset IntermediateField
open SigmaTall (Step Slot field items)
open SigmaTables (constants Broad)
variable {u : Ultrafilter ℕ} {V L r : ℕ → ℕ} {l : Tendsto V u atTop} {w n k : ℕ}
variable {T : Set (U u)} {x a c y b q : ℕ → ℕ}
open SigmaCargo (Scale Mark root Paid Pair pairs normal normal_swap one)

abbrev live (u : Ultrafilter ℕ) (V L : ℕ → ℕ) (w : ℕ) (x q c y b : ℕ → ℕ) :=
  ∀ᶠ n in u,SigmaDuet.Cell w (L (V n)) (x n) (q n) (c n) (y n) (b n)

lemma ready (g : live u V L w x q c y b)
    (e : N u x*N u q∈field l T) (t : N u c∈field l T) (z : N u x∉field l T) :
    Ready w l L T ⟨x,q,c,y,b⟩ ∧ Paid u V L ⟨x,q,c,y,b⟩ := by
  refine ⟨⟨g.mono fun _ a => paired a,?_,?_,t,z⟩,g.mono fun _ a => a.high.le⟩
  · filter_upwards [g] with n a
    exact (Nat.le_mul_of_pos_right _ a.ap).trans ((Nat.le_self_pow (by decide : 2≠0) _).trans
      ((Nat.le_mul_of_pos_left _ a.cp).trans a.cap))
  change N u q*N u x∈field l T
  rwa [mul_comm]

theorem both (s : Saturated w l L T) (g : live u V L w x q c y b)
    (e : N u x*N u q∈field l T) (t : N u c∈field l T) :
    N u x∈field l T ∧ N u q∈field l T := by
  have z : N u x∈field l T := by
    by_contra k
    exact s.stop (.inl ⟨_,ready g e t k⟩)
  have n : N u x≠0 := mk_ne_zero.mpr (g.mono fun _ a => Nat.cast_ne_zero.mpr a.xp.ne')
  refine ⟨z,?_⟩
  simpa only [mul_div_cancel_left₀ _ n] using (field l T).div_mem e z

lemma convert_cell {x a q y b M : ℕ} (p : Pair w M x a q y b) (e : x< q) :
    SigmaDuet.Cell w M x q (a+1) y b := by
  refine ⟨p.room,p.level,p.px,p.pq,p.py,p.bp,e,p.low,p.high,by omega,?_,p.eq⟩
  refine le_trans ?_ p.cap
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ (by have := p.pa.pos;omega : a+1≤3*a)

#print axioms ready
#print axioms both
#print axioms convert_cell
end
end SigmaAccord
