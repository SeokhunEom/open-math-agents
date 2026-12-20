import SigmaPitchTilted
import SigmaPitchClassic

/-! Two fixed rational functions and one fresh prime represent all row types. -/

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

def state {F : Type} [Field F] (x a d : F) : Option ℚ → F
  | none => a*x
  | some _ => d*(x*a)^2

def extra {F : Type} [Field F] (x a d : F) : Option ℚ → F
  | none => d
  | some s => chord s x a

def Row (k M x a d y b : ℕ) : Option ℚ → Prop
  | none => SigmaAccord.Row k M x a d y b
  | some s => Pair k M x d a y b ∧ Room s d x a ∧ s≠0 ∧ 1+s≠0

lemma map_state {F K : Type} [Field F] [Field K] (f : F →+* K) (x a d : F) (j) :
    f (state x a d j)=state (f x) (f a) (f d) j := by
  cases j <;> simp only [state,map_mul,map_pow]

lemma map_extra {F K : Type} [Field F] [Field K] (f : F →+* K) (x a d : F) (j) :
    f (extra x a d j)=extra (f x) (f a) (f d) j := by
  cases j <;> simp only [extra,chord,map_div₀,map_pow,map_zpow₀]

lemma Row.positive {k M x a d y b : ℕ} {j} (p : Row k M x a d y b j) : 0< y := by
  cases j
  · exact SigmaAccord.Row.yp p
  exact (And.left p).py.pos

#print axioms map_state
#print axioms map_extra
#print axioms Row.positive
end
end SigmaPitch
