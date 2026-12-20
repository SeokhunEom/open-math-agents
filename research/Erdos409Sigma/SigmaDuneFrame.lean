import SigmaDuneExcess

/-! Compute each local logarithmic determinant with the derivative in the second direction. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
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

abbrev rows (a q w : I → F) (f : I → J → F) :=
  fun i => row (a i) (q i) (w i) (f i)

abbrev weights (M : F) (a q w : I → F) (g : I → J → F) :=
  fun i => jac M (a i) (q i) (w i) (g i)

structure Frame (s : A → F) (M : F) (a q w : I → F) (f g : I → J → F)
    (d : Columns A I → Derivation ℚ F F) : Prop where
  coordinates : Coordinates (vars s a q) d
  shift : ∀ i,along d i 0 (w i)=1/M
  probe : ∀ i j,along d i 1 (f i j)=g i j*f i j/q i
  nonzero : ∀ i j,f i j≠0
  independent : ∀ i j,i≠j → ∀ k m l,along d i k (rows a q w f j m l)=0

omit [Fintype A] [Fintype I] in
lemma Frame.block (h : Frame s M a q w f g d) (i : I) (t : Option J) :
    area (along d i) (rows a q w f i t)/(∏ k,rows a q w f i t k) =
      weights M a q w g i t := by
  cases t with
  | none =>
    simp [area,rows,row,weights,jac,along_q h.coordinates,h.shift,Fin.prod_univ_two,div_eq_mul_inv]
    ring
  | some j =>
    have n := h.nonzero i j
    simp only [area,rows,row,weights,jac,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    simp [along_a h.coordinates,h.probe,div_eq_mul_inv]
    field_simp

#print axioms Frame.block
end
end SigmaDune
