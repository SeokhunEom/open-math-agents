import SigmaRewindKernels

/-! Recover either of two consecutive stabilized entries from any later window with one row of rational coefficients. -/

namespace SigmaRewind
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
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaWidePath (Tables suffix)
open SigmaRecurrence (atStep Follows companion block)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure)
open SigmaCorrespondence (Linear)
open SigmaTrack3 (Track)
open SigmaTripleStep (Cap)
open SigmaGenericPair (pair)
variable {d e m n j k : ℕ} {M p b q a r : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v w : ℤ}
variable {x y : U u} {t : Track u N}

open SigmaRecurrence (Space)

lemma linear (f : Module.End ℚ (Space (d+1))) :
    ∃ b : Fin (d+1) → ℚ,∀ x,f x 0=∑ j,b j*x j := by
  refine ⟨fun j => f (Pi.single j 1) 0,fun x => ?_⟩
  have e : x=∑ j,x j • (Pi.single j (1:ℚ) : Space (d+1)) := by
    conv_lhs => rw [←Finset.univ_sum_single x]
    apply sum_congr rfl
    intro i _
    funext j
    by_cases h : j=i <;> simp [h]
  conv_lhs => rw [e,map_sum,Finset.sum_apply]
  exact sum_congr rfl fun _ _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

lemma formula (c : Fin (d+1) → ℚ) (n j : ℕ) :
    ∃ b : Fin (d+1) → ℚ,∀ a : ℕ → ℕ,Follows c a n → d+1+j≤n →
    (a (d+1+j):ℚ)=∑ i,b i*(a (n+i.val):ℚ) := by
  obtain ⟨g,h⟩ := rewind (companion c) n
  have e : finrank ℚ (Space (d+1))=d+1 := by simp only [SigmaRecurrence.Space,finrank_pi,Fintype.card_fin]
  obtain ⟨b,p⟩ := linear (((companion c)^j).comp g)
  refine ⟨b,fun a w r => ?_⟩
  have m := p (block d a n)
  rw [LinearMap.comp_apply,←w.orbit le_rfl,h,e,←Module.End.mul_apply,←pow_add,add_comm j,w.orbit r] at m
  rw [w.orbit le_rfl] at m
  simpa only [SigmaRecurrence.block,Fin.val_zero,add_zero] using m

#print axioms linear
#print axioms formula
end
end SigmaRewind
