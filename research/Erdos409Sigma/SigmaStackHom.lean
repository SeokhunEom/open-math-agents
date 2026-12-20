import SigmaStackValues

/-! The stacked value map is a ring homomorphism and preserves inverses of units. -/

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
variable (p : Stack u v)
include p

def Stack.hom (p : Stack u v) : (ℕ → U u) →+* U v where
  toFun := mix v
  map_one' := by
    change liftQ v _=1
    rw [←map_one (liftQ v)]
    apply mk_eq_mk.mpr
    exact p.large fun _ => mk_eq_mk.mp (show liftQ u (1:U u).rep=liftQ u 1 by
      rw [mk_rep,map_one])
  map_zero' := by
    change liftQ v _=0
    apply mk_eq_zero.mpr
    exact p.large fun _ => mk_eq_zero.mp (show liftQ u (0:U u).rep=0 from mk_rep _)
  map_mul' a b := by
    unfold mix
    rw [←map_mul]
    apply mk_eq_mk.mpr
    exact p.large fun j => mk_eq_mk.mp (show liftQ u (a j*b j).rep=
      liftQ u ((a j).rep*(b j).rep) by rw [map_mul,mk_rep,mk_rep,mk_rep])
  map_add' a b := by
    unfold mix
    rw [←map_add]
    apply mk_eq_mk.mpr
    exact p.large fun j => mk_eq_mk.mp (show liftQ u (a j+b j).rep=
      liftQ u ((a j).rep+(b j).rep) by rw [map_add,mk_rep,mk_rep,mk_rep])

lemma Stack.nat (a : ℕ → ℕ → ℕ) :
    p.hom (fun j => variableAt u (a j))=variableAt v (gather a) :=
  p.mix_mk fun j i => (a j i:ℚ)

lemma Stack.nz (h : ∀ j,f j ≠ 0) : p.hom f ≠ 0 := by
  rw [←map_zero p.hom]
  exact p.different (g:=0) h

lemma Stack.inv (h : ∀ j,f j≠0) : p.hom f⁻¹=(p.hom f)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←map_mul,show f⁻¹*f=1 by funext j;exact inv_mul_cancel₀ (h j),map_one]

#print axioms Stack.nat
#print axioms Stack.nz
#print axioms Stack.inv
end
end SigmaStack
