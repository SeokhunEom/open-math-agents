import SigmaDoubleTransfer

/-! Separate the determinant into one two-by-two block for each independent row. -/

namespace SigmaDouble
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
variable {A I F : Type} [Field F] [CharZero F] [Fintype A] [Fintype I]
variable {s : A → F} {x : Columns A I → F} {d : Columns A I → Derivation ℚ F F}
variable {a q w b r X Y z : I → F} {M : F}

omit [CharZero F] in
lemma by_pairs (L : Matrix (I × Fin 2) (I × Fin 2) F)
    (h : ∀ i j,i≠j → ∀ k l,L (i,k) (j,l)=0) :
    L.det = ∏ i,(L (i,0) (i,0)*L (i,1) (i,1)-L (i,0) (i,1)*L (i,1) (i,0)) := by
  let B := fun i => Matrix.of fun k l => L (i,k) (i,l)
  let e := Equiv.prodComm I (Fin 2)
  have z : L = (Matrix.blockDiagonal B).submatrix e e := by
    ext ⟨i,k⟩ ⟨j,l⟩
    change L (i,k) (j,l) = Matrix.blockDiagonal B (k,i) (l,j)
    by_cases b : i=j
    · subst j
      rw [Matrix.blockDiagonal_apply_eq]
      rfl
    rw [h _ _ b,Matrix.blockDiagonal_apply_ne _ _ _ b]
  conv_lhs => rw [z,Matrix.det_submatrix_equiv_self,Matrix.det_blockDiagonal]
  simp only [Matrix.det_fin_two,B,Matrix.of_apply]

def area (d : Fin 2 → Derivation ℚ F F) (f : Fin 2 → F) :=
  d 0 (f 0)*d 1 (f 1)-d 0 (f 1)*d 1 (f 0)

lemma separate (c : Coordinates x d)
    (e : ∀ j,x (.inl j)=s j) (f : I → Mode → Fin 2 → F)
    (u : ∀ i j,i≠j → ∀ k m l,d (.inr (i,k)) (f j m l)=0) (t : I → Mode) :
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

#print axioms by_pairs
#print axioms area
#print axioms separate
end
end SigmaDouble
