import SigmaPitchData

/-! A uniform interface for one profitable column and its two fixed quantities. -/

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

def Menu (J : Type) (E : IntermediateField ℚ (U u)) (x t z : U u) (y : ℕ → ℕ) :=
  ∃ f g : J → U u,
    (∀ j,f j∈E) ∧ (∀ j,f j≠0) ∧ (∀ j,g j≠0) ∧
    (∀ δ : Derivation ℚ (U u) (U u),δ t=0 → δ z=0 → ∀ j,ld δ (f j)=g j*ld δ x) ∧
    ∀ᶠ i in u,Admits f g i (log (y i:ℝ))

lemma Menu.convert (m : Menu J E x t z y) (p : J' → J) (s : Function.Surjective p) :
    Menu J' E x t z y := by
  obtain ⟨f,g,b,n,k,d,h⟩ := m
  refine ⟨f ∘ p,g ∘ p,fun i => b _,fun i => n _,fun i => k _,fun δ a c i => d δ a c _,?_⟩
  filter_upwards [h] with i e
  obtain ⟨r,v,a⟩ := e
  refine ⟨_,v,fun w => ?_⟩
  obtain ⟨j,g⟩ := a w
  obtain ⟨j,rfl⟩ := s j
  exact ⟨j,g⟩

abbrev Charts (k : ℕ) := SigmaAccord.Chart k ⊕ Option Mode

instance (k : ℕ) : Nonempty (Charts k) := ⟨.inr none⟩

lemma members (t : N u a*(N u q*N u r)^2∈E) (hq : N u q∈E) (hr : N u r∈E)
    (nq : N u q≠0) (nr : N u r≠0) : primeField u a q r ≤ E.toSubfield := by
  refine least ?_ hq hr
  change N u a∈E
  rw [←mul_div_cancel_right₀ (N u a) (pow_ne_zero 2 (mul_ne_zero nq nr))]
  exact div_mem t (pow_mem (mul_mem hq hr) _)

#print axioms Menu.convert
#print axioms members
end
end SigmaPitch
