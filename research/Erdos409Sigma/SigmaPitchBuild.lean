import SigmaPitchRows

/-! A common local estimate holds with the same family of choices in each row. -/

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
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
variable {u : Ultrafilter ℕ} {s : ℚ} {V a q r y b : ℕ → ℕ}
variable {x z w : U u} {P : Subfield (U u)} {D : Derivation ℚ (U u) (U u)}
open SigmaSpin (input fixedPart)
open SigmaContact (output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaCargo (Pair)
open SigmaSpin (Room)
variable {M : ℕ → ℕ} {k : ℕ}
open IntermediateField
variable {J J' : Type} {E : IntermediateField ℚ (U u)}
variable {t : U u}
variable {d : ℕ → ℕ}

theorem build {j : Option ℚ} {P : IntermediateField ℚ (U u)}
    (l : Tendsto M u atTop) (h : ∀ᶠ i in u,Row k (M i) (q i) (a i) (d i) (y i) (b i) j)
    (m : state (N u q) (N u a) (N u d) j∈P.acl)
    (c : extra (N u q) (N u a) (N u d) j∈P.acl) (n : N u q∈P.acl)
    (v : D (N u q)=1) (e : D (state (N u q) (N u a) (N u d) j)=0)
    (f : D (extra (N u q) (N u a) (N u d) j)=0) :
    Menu (Charts k) P.acl (N u q) (state (N u q) (N u a) (N u d) j)
      (extra (N u q) (N u a) (N u d) j) y := by
  have nz : N u q≠0 := by
    intro g
    rw [g,map_zero] at v
    exact zero_ne_one v
  cases j with
  | none =>
    have z : N u a∈P.acl := by
      rw [←mul_div_cancel_right₀ (N u a) nz]
      exact div_mem m n
    exact classic h n z c
  | some s =>
    simp only [Row] at h
    obtain ⟨_,_,_,sn,sv⟩ := h.exists
    exact tilted l (h.mono fun _ p => p.1) (h.mono fun _ p => p.2.1) sn sv m n
      (recover nz n c) (D:=D) ⟨e,f⟩ v

#print axioms build
end
end SigmaPitch
