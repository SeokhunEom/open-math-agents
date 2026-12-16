import SigmaPlaceLift

/-! A power saving for prescribed polynomial congruences at the second prime, uniformly in the coefficients. -/

namespace SigmaPlace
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}
open Polynomial

lemma divide_int {y : ℕ → ℤ}
    (s : ∀ᶠ i in u,(r i:ℤ) ∣ y i) (p : ∀ᶠ i in u,(r i).Prime) :
    liftQ u (fun i => (y i:ℚ))/variableAt u r ∈ place u r := by
  choose! w g using fun i (h : (r i:ℤ) ∣ y i) => h
  have e : liftQ u (fun i => (y i:ℚ)) =
      variableAt u r * liftQ u (fun i => (w i:ℚ)) := by
    rw [variableAt,←map_mul]
    apply mk_eq_mk.mpr
    filter_upwards [s] with i t
    simp only [Pi.mul_apply,g i t,Int.cast_mul,Int.cast_natCast]
  rw [e,mul_div_cancel_left₀ _ (prime_nz p)]
  exact (clear_mk _ _).mpr (by simp)

theorem residues (d k : ℕ) : sparse (residue d k) := by
  apply sparse_of_avoid
  intro u N A R y l s h b t
  obtain ⟨P,Q,f⟩ := window l s h
  let v := fun j : Fin (d+1) => (⟨liftQ u (fun i => (y i j:ℚ)),
    coefficient l (b.map fun p => p j) (t.mono fun _ e => e.2.1 j)⟩ : constants l)
  have e (j) : (v j : U u)=liftQ u (fun i => (y i j:ℚ)) := rfl
  apply f.avoid (poly v) (live (t.mono fun _ p => p.1) e)
  rw [transfer _ e]
  exact divide_int (t.mono fun _ p => p.2.2) f.prime

#print axioms divide_int
#print axioms residues
end
end SigmaPlace
