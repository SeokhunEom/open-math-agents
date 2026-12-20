import SigmaPitchCapture

/-! The two degenerate slopes are already covered by the earlier saturation theorem. -/

namespace SigmaPitch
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

open SigmaCargo (Scale Mark root Paid seed past tack past_prev past_last prev last count seed_tack read)


open SigmaCargo (Pair pairs normal)
open SigmaSpin (Room)
variable {T : Set (U u)} {x a q y b : ℕ → ℕ} {s : ℚ}

theorem complete (h : Saturated w l L T) (g : pairs u V L w x a q y b)
    (m : normal u x a q∈field l T) (room : ∀ᶠ n in u,Room s (a n) (x n) (q n))
    (v : chord s (N u x) (N u q)∈field l T) :
    N u x∈field l T ∧ N u a∈field l T ∧ N u q∈field l T ∧ N u b*(N u y)^2∈field l T := by
  obtain ⟨_,_,_,t,e⟩ := SigmaAccord.triple h.previous g m
  have k : N u x∈field l T := by
    by_cases sn : s=0
    · subst s
      simp [chord] at v
      exact t.mpr (e.mpr v)
    by_cases sv : 1+s=0
    · have ns : s= -1 := by linear_combination sv
      subst s
      have p : N u x*N u q∈field l T := by
        simpa [chord,mul_comm] using v
      have nx : N u x≠0 := SigmaPlace.prime_nz (g.mono fun _ z => z.px)
      have nq : N u q≠0 := SigmaPlace.prime_nz (g.mono fun _ z => z.pq)
      apply t.mpr
      rw [←mul_div_cancel_right₀ (N u a) (pow_ne_zero 2 (mul_ne_zero nx nq))]
      exact div_mem m (pow_mem p _)
    exact capture h g m room sn sv v
  have d := t.mp k
  have j := e.mp d
  exact ⟨k,d,j,(SigmaAccord.finish g m k j).2⟩

#print axioms complete
end
end SigmaPitch
