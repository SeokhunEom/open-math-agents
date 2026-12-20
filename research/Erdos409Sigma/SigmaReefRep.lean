import SigmaReefFallback

/-! Specialization of the chart and its derivative to a single observation. -/

namespace SigmaReef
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
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaAccord (Chart Row Pays point factor)
open IntermediateField
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}

def X (u : Ultrafilter ℕ) (x a c : ℕ → ℕ) (j : Chart w) :=
  point (N u x) (N u a) (N u c) j

def Z (u : Ultrafilter ℕ) (x a c : ℕ → ℕ) (j : Chart w) :=
  factor (N u x) (N u a) (N u c) j

lemma rep (u : Ultrafilter ℕ) (x a c : ℕ → ℕ) (j : Chart w) :
    ∀ᶠ i in u,point (x i:ℚ) (a i) (c i) j=(X u x a c j).rep i ∧
      factor (x i:ℚ) (a i) (c i) j=(Z u x a c j).rep i := by
  apply Filter.Eventually.and
  · apply mk_eq_iff.mp
    symm
    exact SigmaAccord.transport_point (u:=u) (φ:=RingHom.id (U u))
      (s:=fun i => (x i:ℚ)) (t:=fun i => (a i:ℚ)) (f:=fun i => (c i:ℚ))
      (x:=N u x) (a:=N u a) (d:=N u c) rfl rfl rfl j
  apply mk_eq_iff.mp
  symm
  exact SigmaAccord.transport_factor (u:=u) (φ:=RingHom.id (U u))
    (s:=fun i => (x i:ℚ)) (t:=fun i => (a i:ℚ)) (f:=fun i => (c i:ℚ))
    (x:=N u x) (a:=N u a) (d:=N u c) rfl rfl rfl j

lemma settle {I : Type} [Finite I] {P : ℕ → I → Prop} (h : ∀ᶠ i in u,∃ j,P i j) :
    ∃ j,∀ᶠ i in u,P i j := by
  by_contra! b
  have t := eventually_all.mpr b
  obtain ⟨_,⟨j,f⟩,k⟩ := (h.and t).exists
  exact k j f

#print axioms rep
#print axioms settle
end
end SigmaReef
