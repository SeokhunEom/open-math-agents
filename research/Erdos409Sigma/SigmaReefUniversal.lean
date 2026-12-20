import SigmaReefMenu
import SigmaReefRep

/-! Use one menu throughout the ultrafilter and account for every place on that menu. -/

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

def Fits (u : Ultrafilter ℕ) (w : ℕ) (M x a c y b : ℕ → ℕ) :=
  ∀ᶠ i in u,Row w (M i) (x i) (a i) (c i) (y i) (b i)

lemma Fits.valid (g : Fits u w M x a c y b) (j : Chart w) :
    X u x a c j≠0 ∧ Z u x a c j≠0 := by
  exact SigmaAccord.regular (I:=Unit) (M:=M) (x:=fun i _ => x i)
    (a:=fun i _ => a i) (p:=fun i _ => c i) (y:=fun i _ => y i) (b:=fun i _ => b i)
    (g.mono fun _ e _ => e) () j

lemma Fits.menu (g : Fits u w M x a c y b) :
    ∃ e : Slot → Chart w,∀ᶠ i in u,
      Admits (X u x a c ∘ e) (Z u x a c ∘ e) i (log (y i:ℝ)) := by
  obtain ⟨e,d⟩ := settle (P:=fun i e => Offers (x i) (a i) (c i) (y i) e)
    (g.mono fun _ h => offers h)
  refine ⟨e,?_⟩
  filter_upwards [d,eventually_all.mpr (fun t => rep u x a c (e t))] with i s p
  refine ⟨_,earnings _,fun v => ?_⟩
  obtain ⟨t,b⟩ := s v
  exact ⟨t,by simpa only [Function.comp_apply,←(p t).1,←(p t).2] using b⟩

#print axioms Fits
#print axioms Fits.valid
#print axioms Fits.menu
end
end SigmaReef
