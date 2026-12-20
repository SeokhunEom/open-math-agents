import SigmaPadEnvelope

/-! Cost a prescribed number of digits using a subpower table. -/

namespace SigmaPad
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
open SigmaTables (Broad constants plain atIndex)
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes
open SigmaProbes (lift sample form combine compose tables equation tensor)
open SigmaCoarse SigmaPeak
open SigmaShift (line row)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
variable {V : ℕ → (I → ℚ) → Prop} {m n : ℕ} {Y : I → A p l}
variable {E D H : ℕ → I → ℚ} {J : ℕ → I → A p l} {F : SigmaJets.System (K p l)}

lemma precision_round (x : A p l) (h : Light p u N j) :
    ∃ b : ℕ → ℚ,Small u N plain b ∧ ∀ᶠ i in u,
      padicNorm p (x.val.rep i-b i) ≤ ((p:ℚ)^j i)⁻¹ := by
  let a i := x.val.rep i/((p:ℚ)^j i)
  have m : liftQ u a∈A p l := by
    have e : liftQ u a=x.val*(SigmaShift.sh u p j)⁻¹ := by
      rw [SigmaShift.sh,←mk_rep x.val,←mk_inv,←map_mul]
      exact congrArg _ (funext fun _ => div_eq_mul_inv _ _)
    rw [e]
    exact mul_mem x.property (SigmaShift.paid l h)
  obtain ⟨b,g,v⟩ := within l p ⟨_,m⟩
  refine ⟨_,(g.pair (h.narrow.small l)).map (fun t => t.1*(p:ℚ)^t.2),?_⟩
  filter_upwards [v,eventually_rep_mk u a] with i y e
  change padicNorm p ((liftQ u a).rep i-b i)≤1 at y
  rw [show (liftQ u a).rep i = a i from e] at y
  have t := mul_le_mul_of_nonneg_right y (padicNorm.nonneg (p:=p) ((p:ℚ)^j i))
  rw [←padicNorm.mul,sub_mul,show a i*(p:ℚ)^j i=x.val.rep i from
    div_mul_cancel₀ _ (SigmaCoarse.positive p (j i)).ne',one_mul,power] at t
  exact t

#print axioms precision_round
end
end SigmaPad
