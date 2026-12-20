import SigmaDuneFrame

/-! The complete determinant factors into a shared payment and the selected row weights. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)
variable {J I A : Type} {a q r M n k K d w : ℕ} {v : Place ℚ}
variable {p b : Place ℚ → ℝ} {ε C B : ℝ}
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {h : ℕ → Place ℚ → ℝ}
open SigmaRank (ld)
open SigmaIncline (Admits)
variable {f g : J → ℚ} {F : Type} [Field F]
open SigmaGenericPair (variableAt)
variable {T Q : ℕ → ℕ} {Y Z : J → U u}
open SigmaSum
open SigmaDouble (Columns prod_price shared_price expense area by_pairs vars along)
open SigmaVolumeModel SigmaRelativeBudget
variable [Fintype A] [Fintype I]
open SigmaVolumeTest
variable {s : ℕ → A → ℕ} {H : ℕ → ℝ} {δ : ℝ}
open SigmaDouble (lift liftprod)
open SigmaDouble (along_a along_q)
variable [CharZero F] {s : A → F} {d : Columns A I → Derivation ℚ F F}
variable {a q w : I → F} {M : F} {f g : I → J → F}

lemma Frame.formula (h : Frame s M a q w f g d) (t : I → Option J) :
    logdet d (join s (rows a q w f) t) = volume s (weights M a q w g) t := by
  have v := separate h.coordinates (s:=s) (fun _ => rfl) _ h.independent t
  unfold logdet
  rw [v]
  change (∏ i,area (along d i) (rows a q w f i (t i))) / _ = _
  simp only [join,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.prod_prod_type,volume,←h.block,prod_div_distrib]
  ring

#print axioms Frame.formula
end
end SigmaDune
