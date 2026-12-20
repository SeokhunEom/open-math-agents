import SigmaVolume3Anchors
import SigmaVolume3Affine

/-! Each shift has derivative one over the common modulus. -/

namespace SigmaVolume3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ} {a : ℕ → Fin 3 → ℕ}

open SigmaDouble (labels parameters nat_small along_map copiesAt)
variable {T : Set (U u)} {X : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample}

variable {e : Samples u v N a T k K t} {g : I → Choice t}

open SigmaDouble (closureOf rationalDer)
variable {D : Fin 3 → Partial l}
variable {d' : Columns A I → Derivation ℚ (U v) (U v)}


variable (p : Accounts e l s) (g : I → Choice t)
include p

lemma Accounts.mem (i) :
    variableAt v (shifted a (g i)) ∈ Hull (vars (Z v s) (copy g a v)) := by
  have f := initial (Z v s) (copy g a v) i
  have z := inside (Z v s) (copy g a v)
  have h := eq_div_iff e.mn |>.mpr ((mul_comm _ _).trans (e.affine g i))
  rw [h]
  exact div_mem (add_mem (z p.off) (add_mem (f 0)
    (add_mem (mul_mem (z p.slope_mem) (f 1)) (mul_mem (z p.turn_mem) (f 2))))) (z p.mod)

variable (c₀ : Coordinates (vars (Z v s) (copy g a v)) d')
include c₀

lemma Accounts.motion (i j : I) (k) :
    along d' i k (variableAt v (shifted a (g j))) =
    (along d' i k (copy g a v j 0)+(atSample v t slope*along d' i k (copy g a v j 1)+
      atSample v t turn*along d' i k (copy g a v j 2)))/atSample v t modulus := by
  have w := congrArg (along d' i k) (e.affine g j)
  simp only [map_add,Derivation.leibniz,atSample,along_fixed c₀ _ _ p.mod,
    along_fixed c₀ _ _ p.off,along_fixed c₀ _ _ p.slope_mem,along_fixed c₀ _ _ p.turn_mem,
    smul_eq_mul,mul_zero,zero_add,add_zero] at w
  exact (eq_div_iff e.mn).mpr ((mul_comm _ _).trans w)

#print axioms Accounts.mem
#print axioms Accounts.motion
end
end SigmaVolume3
