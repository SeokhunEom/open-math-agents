import SigmaAccordKnown

/-! A known prime of odd multiplicity suffices to recover both squared primes and the next state. -/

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

lemma factors (g : pairs u V L w x a q y b)
    (h : normal u x a q∈field l T) (m : N u a ∈ field l T) :
    N u x*N u q∈field l T ∧ N u (fun i => a i+1)∈field l T := by
  have n : N u a≠0 := mk_ne_zero.mpr (g.mono fun _ p => Nat.cast_ne_zero.mpr p.pa.ne_zero)
  unfold SigmaCargo.normal at h
  refine ⟨extract ?_,?_⟩
  · simpa only [mul_div_cancel_left₀ _ n] using (field l T).div_mem h m
  rw [N_add,one]
  exact add_mem m (one_mem _)

theorem known (s : Saturated w l L T) (g : pairs u V L w x a q y b)
    (h : normal u x a q∈field l T) (m : N u a ∈ field l T) :
    N u x∈field l T ∧ N u q∈field l T ∧ N u b*(N u y)^2∈field l T := by
  obtain ⟨e,t⟩ := factors g h m
  have z : N u q∈field l T := by
    by_cases o : ∀ᶠ n in u,x n< q n
    · exact (both (c:=fun i => a i+1) (y:=y) (b:=b) s ((g.and o).mono fun _ p => convert_cell p.1 p.2) e t).2
    have r := Ultrafilter.eventually_not.mpr o
    rw [mul_comm] at e
    exact (both (c:=fun i => a i+1) (y:=y) (b:=b) s ((g.and r).mono fun _ p =>
      convert_cell p.1.swap (lt_of_le_of_ne (not_lt.mp p.2) p.1.qx)) e t).1
  have v := SigmaCargo.finish s.previous g h z
  exact ⟨v.1,z,v.2.2⟩

#print axioms factors
#print axioms known
end
end SigmaAccord
