import SigmaVolume3Combine

/-! Split the determinant into independent three-dimensional blocks. -/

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

variable {A I F B : Type} [Field F] [CharZero F] [Fintype A] [Fintype I]
variable {s : A → F} {x : Columns A I → F} {d : Columns A I → Derivation ℚ F F}

omit [CharZero F] in
lemma by_triples (L : Matrix (I × Fin 3) (I × Fin 3) F)
    (h : ∀ i j,i≠j → ∀ k l,L (i,k) (j,l)=0) :
    L.det = ∏ i,(Matrix.of fun k l => L (i,k) (i,l)).det := by
  let B := fun i => Matrix.of fun k l => L (i,k) (i,l)
  let e := Equiv.prodComm I (Fin 3)
  have z : L = (Matrix.blockDiagonal B).submatrix e e := by
    ext ⟨i,k⟩ ⟨j,l⟩
    change L (i,k) (j,l) = Matrix.blockDiagonal B (k,i) (l,j)
    by_cases b : i=j
    · subst j
      rw [Matrix.blockDiagonal_apply_eq]
      rfl
    rw [h _ _ b,Matrix.blockDiagonal_apply_ne _ _ _ b]
  conv_lhs => rw [z,Matrix.det_submatrix_equiv_self,Matrix.det_blockDiagonal]


def cube {K : Type} [Field K] [Algebra K F] (d : Fin 3 → Derivation K F F) (f : Fin 3 → F) :=
  (Matrix.of fun k l => d k (f l)).det

lemma separate (c : Coordinates x d)
    (e : ∀ j,x (.inl j)=s j) (f : I → B → Fin 3 → F)
    (u : ∀ i j,i≠j → ∀ k m l,d (.inr (i,k)) (f j m l)=0) (t : I → B) :
    ordinary d (join s f t) =
      ∏ i,cube (fun k => d (.inr (i,k))) (f i (t i)) := by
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
  have v := by_triples L.toBlocks₂₂ (fun i j p k l => u i j p k (t j) l)
  trans L.toBlocks₂₂.det
  · unfold ordinary
    convert! h using 3
  exact v

#print axioms by_triples
#print axioms separate
end
end SigmaVolume3
