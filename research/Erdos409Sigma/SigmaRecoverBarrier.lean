import SigmaRecoverInvariants

/-! No polynomial obstruction built from an invariant logarithmic derivative can vanish modulo the third base. -/

namespace SigmaRecover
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaPlace
open Polynomial
variable {P₁ Q₁ : Partial l} {v g h : U u}
open SigmaBranch (flow flow_a flow_q zeroAt clear_third contains)

lemma stable (s : h∈belongs l a q) (t : w∈belongs l a q) :
    check h w∈belongs l a q := by
  let g := algebraMap (belongs l a q) (U u)
  let A := (⟨h,s⟩ : belongs l a q)
  let B := (⟨w,t⟩ : belongs l a q)
  have q : g (check A B)=check h w := by
    simp only [check,obstruction,lhs,rhs,map_add,map_pow,map_one,map_sub,map_ofNat,map_mul]
    rfl
  rw [←q]
  exact (check A B).property

lemma fixed (s : D h=0) (t : D w=0) :
    D (check h w)=0 := by
  simp [check,obstruction,lhs,rhs,Derivation.leibniz,Derivation.leibniz_pow,s,t,
    show D (2:U u)=0 by simpa only [map_ofNat] using D.map_algebraMap (2:constants l),
    show D (3:U u)=0 by simpa only [map_ofNat] using D.map_algebraMap (3:constants l)]

lemma avoid (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (t : w∈belongs l a q) (k : flow a q P Q w=0) :
    ¬zeroAt u z (check (variableAt u b*variableAt u r^2) w) := by
  have n := exclude (f.step.mono fun _ g => g.dst.ap.pos)
    (f.step.mono fun _ g => g.dst.qp.pos) w
  exact algebraic_unit e.prime (state e)
    (algebraic f (stable (mul_mem f.output (pow_mem f.next _)) t) (fixed (still f) k)) n

#print axioms stable
#print axioms fixed
#print axioms avoid
end
end SigmaRecover
