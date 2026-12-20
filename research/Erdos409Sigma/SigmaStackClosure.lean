import SigmaStackHom

/-! A field homomorphism respects algebraic closure after enlarging constants. -/

namespace SigmaStack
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
open SigmaLinear hiding rational
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
open SigmaGenericPair (pair)
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaThreeMin (Step)
open SigmaBorder (High Scale Order)
open SigmaShortRank (pool)
variable {I J : Type} {d k m n : ℕ} {f g h : ℕ → U u} {r : ℕ → ℕ → ℚ}
variable {a q b c z w : ℕ → ℕ → ℕ}
variable {x y t : U u} {W : Submodule (constants l) (U u)}

lemma carry {L M : Type} [Field L] [Field M] {F : Subfield L} {K : Subfield M}
    (f : L →+* M) (k : ∀ t∈F,f t∈K) {S : Set L} {x : L}
    (h : x∈(adjoin F S).acl) :
    f x∈(adjoin K (f '' S)).acl := by
  let A := adjoin F S
  let B := adjoin K (f '' S)
  have a (z : L) (e : z∈A) : f z∈B := by
    induction e using IntermediateField.adjoin_induction with
    | mem y m => exact subset_adjoin _ _ ⟨y,m,rfl⟩
    | algebraMap t => exact B.algebraMap_mem (⟨_,k _ t.property⟩ : K)
    | add _ _ _ _ i j => rw [map_add];exact add_mem i j
    | mul _ _ _ _ i j => rw [map_mul];exact mul_mem i j
    | inv _ _ i => rw [map_inv₀];exact inv_mem i
  let g : A →+* B := (f.comp (algebraMap A L)).codRestrict B (fun x => a _ x.property)
  obtain ⟨q,n,e⟩ := mem_acl.mp h
  apply mem_acl.mpr
  refine ⟨q.map g,(Polynomial.map_ne_zero_iff g.injective).mpr n,?_⟩
  rw [←Polynomial.map_aeval_eq_aeval_map (ψ:=f) (φ:=g) rfl,e,map_zero]

def Stack.copy (p : Stack u v) : U u →+* U v := p.hom.comp (Pi.constRingHom ℕ (U u))

#print axioms carry
end
end SigmaStack
