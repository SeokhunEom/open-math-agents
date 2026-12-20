import SigmaVolume3Blocks
import SigmaVolume3Axes

/-! Evaluate all the logarithmic Jacobians from the diagonal blocks. -/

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

variable {A I F : Type} [Field F] [CharZero F]
variable {s : A → F} {d : Columns A I → Derivation ℚ F F} {x : I → Fin 3 → F}

variable {B : Type} {f : I → B → Fin 3 → F} {g : I → B → F}

structure Frame (s : A → F) (x : I → Fin 3 → F) (f : I → B → Fin 3 → F) (g : I → B → F)
    (d : Columns A I → Derivation ℚ F F) : Prop where
  coordinates : Coordinates (vars s x) d
  mem : ∀ i b j,f i b j∈Hull (vars s x)
  block : ∀ i b,cube (along d i) (f i b)=g i b*∏ j,f i b j
  independent : ∀ i j,i≠j → ∀ k m l,along d i k (f j m l)=0

variable (h : Frame s x f g d)
include h

lemma Frame.member (t : I → B) (j : Columns A I) :
    join s f t j∈Hull (vars s x) := by
  rcases j with j|⟨i,j⟩
  · exact axis (vars s x) (.inl j)
  exact h.mem _ _ _

lemma Frame.formula [Fintype A] [Fintype I] (t : I → B)
    (n : ∀ i b j,f i b j≠0) :
    SigmaVolumeModel.logdet d (join s f t) = volume s g t := by
  have u := separate h.coordinates (s:=s) (fun _ => rfl) f h.independent t
  unfold SigmaVolumeModel.logdet
  rw [u]
  change (∏ i,cube (along d i) (f i (t i))) / _ = _
  simp only [h.block,join,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.prod_prod_type,volume,prod_mul_distrib]
  have z : (∏ i,∏ j,f i (t i) j)≠0 :=
    prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => n i _ _
  rw [mul_div_mul_right _ _ z,div_eq_inv_mul]

#print axioms Frame.member
#print axioms Frame.formula
end
end SigmaVolume3
