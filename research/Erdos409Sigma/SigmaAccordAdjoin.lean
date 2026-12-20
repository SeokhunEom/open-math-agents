import SigmaAccordFree

/-! Adjoining the odd-multiplicity prime first makes both squared roots algebraic. -/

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

lemma downstream (s : Saturated w l L T) (g : pairs u V L w x a q y b)
    (h : normal u x a q∈field l T) :
    N u x∈field l (insert (N u a) T) ∧ N u q∈field l (insert (N u a) T) := by
  let S := insert (N u a) T
  have le : field l T ≤ field l S :=
    acl_mono (adjoin.mono _ _ _ (Set.subset_insert _ _))
  have m : N u a∈field l S := le_acl _ (subset_adjoin _ _ (.inl rfl))
  by_cases z : N u a∈field l T
  · have v := known s g h z
    exact ⟨le v.1,le v.2.1⟩
  obtain ⟨p,t⟩ := factors g (le h) m
  have e (X Q : ℕ → ℕ) (f : live u V L w X Q (fun n => a n+1) y b)
      (d : N u X*N u Q∈field l S) : N u X∈field l S ∧ N u Q∈field l S := by
    have k : N u X∈field l S := by
      by_contra o
      obtain ⟨u₁,v⟩ := ready f d t o
      exact s.stop (.inr ⟨aux a x q,_,start g h z,u₁,v⟩)
    have a' : N u X≠0 := mk_ne_zero.mpr (f.mono fun _ v => Nat.cast_ne_zero.mpr v.xp.ne')
    exact ⟨k,by simpa only [mul_div_cancel_left₀ _ a'] using (field l S).div_mem d k⟩
  by_cases o : ∀ᶠ n in u,x n< q n
  · exact e x q ((g.and o).mono fun _ v => convert_cell v.1 v.2) p
  have r := Ultrafilter.eventually_not.mpr o
  rw [mul_comm] at p
  exact (e q x ((g.and r).mono fun _ v =>
    convert_cell v.1.swap (lt_of_le_of_ne (not_lt.mp v.2) v.1.qx)) p).symm

#print axioms downstream
end
end SigmaAccord
