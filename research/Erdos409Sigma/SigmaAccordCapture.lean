import SigmaAccordLimit

/-! A mixed saturation exists and preserves all the earlier one-root and two-root conclusions. -/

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

structure Saturated (w : ℕ) (l : Tendsto V u atTop) (L : ℕ → ℕ) (T : Set (U u)) : Prop where
  stop : ¬Extension w l L T

lemma spaces (l : Tendsto V u atTop) (h : Scale w u V L r) :
    ∃ T : Set (U u),T.Finite ∧ N u r∈field l T ∧ T.ncard≤2*w+1 ∧ Saturated w l L T := by
  obtain ⟨T,t,b,e,j⟩ := saturate l h
  exact ⟨T,t,le_acl _ (subset_adjoin _ _ b),e,⟨j⟩⟩

lemma extract {z : U u} (h : z^2∈field l T) : z∈field l T :=
  mem_acl.mpr (IsAlgebraic.of_pow (by decide : 0<2) (mem_acl.mp h))

def marked (p : Mark) : Mark := ⟨p.x,fun i => p.a i*p.x i,p.d,p.y,p.b⟩

lemma admit_row {p : Mark} (h : SigmaCargo.Ready w l L T p) : Ready w l L T (marked p) := by
  have e : ∀ᶠ i in u,1< p.a i := by
    by_contra! no
    have u₀ : N u p.a=1 := by
      rw [←one u]
      apply N_eq
      filter_upwards [no,h.row] with n y z
      exact y.antisymm z.ap
    have t := h.state
    rw [SigmaCargo.input,u₀,one_mul] at t
    exact h.fresh (extract t)
  refine ⟨?_,h.cap,?_,h.coeff,h.fresh⟩
  · filter_upwards [e,h.row] with n t z
    exact single z t
  change N u (fun i => p.a i*p.x i)*N u p.x∈field l T
  rw [N_mul,mul_assoc,←sq]
  exact h.state

lemma Saturated.previous (s : Saturated w l L T) : SigmaCargo.Saturated w l L T := by
  constructor
  rintro (⟨p,z,y⟩|⟨p,q,z,e,y⟩)
  · exact s.stop (.inl ⟨marked p,admit_row z,y⟩)
  exact s.stop (.inr ⟨marked p,marked q,admit_row z,admit_row e,y⟩)

#print axioms spaces
#print axioms extract
#print axioms admit_row
#print axioms Saturated.previous
end
end SigmaAccord
