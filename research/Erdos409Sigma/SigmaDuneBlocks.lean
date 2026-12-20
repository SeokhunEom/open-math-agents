import SigmaDuneSum

/-! The determinant splits into independent two-coordinate factors for an arbitrary menu. -/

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

variable [CharZero F] {s : A → F} {x : Columns A I → F} {d : Columns A I → Derivation ℚ F F}

lemma separate (c : Coordinates x d)
    (e : ∀ j,x (.inl j)=s j) (f : I → J → Fin 2 → F)
    (u : ∀ i j,i≠j → ∀ k m l,d (.inr (i,k)) (f j m l)=0) (t : I → J) :
    ordinary d (join s f t) =
      ∏ i,area (fun k => d (.inr (i,k))) (f i (t i)) := by
  let L := Matrix.of fun i j => d i (join s f t j)
  have a (j i) : L (.inr j) (.inl i)=0 := by
    change d (.inr j) (s i)=0
    rw [←e,c.dual]
    simp
  have b (i j) : L.toBlocks₁₁ i j=if i=j then (1:F) else 0 := by
    change d (.inl i) (s j)=_
    rw [←e,c.dual]
    simp
  have h := SigmaSaving.blocks L (Or.inr a)
  rw [SigmaSaving.diag L.toBlocks₁₁ (fun _ => 1) b,prod_const_one,one_mul] at h
  have v := by_pairs L.toBlocks₂₂ (fun i j p k l => u i j p k (t j) l)
  trans L.toBlocks₂₂.det
  · unfold ordinary
    convert! h using 3
  exact v

#print axioms separate
end
end SigmaDune
