import SigmaLogarithmPotential
import SigmaLogarithmPrimitive

/-! The bracket of the two outer bases divided by the third cannot be a table constant. -/

namespace SigmaLogarithm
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
open SigmaRecover (motion weight)

lemma inside_pot (f : Window a q r b P Q) (g : x∈belongs l a q)
    (j : w∈constants l) : pot q (flow a q P Q) x w∈belongs l a q := by
  have p : variableAt u a∈belongs l a q := source_mem l a q true
  have s : variableAt u q∈belongs l a q := source_mem l a q false
  have h := derivatives f.basis p s g g
  have k : w∈belongs l a q := (belongs l a q).algebraMap_mem ⟨_,j⟩
  have t : 2*variableAt u q+1∈belongs l a q :=
    add_mem (mul_mem (by simp) s) (one_mem _)
  have e : flow a q P Q x∈belongs l a q := by
    simp only [flow,SigmaBranch.Φ,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul]
    exact sub_mem (mul_mem (add_mem (add_mem (pow_mem s _) s) (one_mem _)) h.2)
      (mul_mem (mul_mem (add_mem p (one_mem _)) t) h.1)
  exact div_mem (neg_mem (add_mem (div_mem e g) (mul_mem k g))) t

lemma ratio (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (j : Walk a q r b z c P Q) (m : Function.Commute P Q) :
    area P Q r z q/variableAt u z∉constants l := by
  intro v
  let D := flow a q P Q
  have h : D (variableAt u r*(P (variableAt u z)/variableAt u z))=0 := by
    have k : D (area P Q r z q/variableAt u z)=0 := D.map_algebraMap ⟨_,v⟩
    simpa only [area,jac,show P (variableAt u q)=0 from f.basis.2.1,
      show Q (variableAt u q)=1 from f.basis.2.2.2,mul_one,mul_zero,sub_zero,mul_div_assoc] using k
  have y := log_step (prime_nz f.prime) (prime_nz e.prime) h j.expression
  have p : P (2*variableAt u q+1)=0 := by
    simp only [map_add,Derivation.leibniz,Derivation.map_one_eq_zero,
      show P (variableAt u q)=0 from f.basis.2.1,
      show P (2:U u)=0 by simpa only [map_ofNat] using P.map_algebraMap (2:constants l),
      smul_zero,add_zero]
  have k : P (SigmaSharp.factor P Q r b z)=0 := P.map_algebraMap ⟨_,j.constant_factor⟩
  exact no_primitive f j.next' (inside_pot f j.next' j.constant_factor) (prime_nz e.prime)
    (motion j f e m) (primitive (chain f m _) y k p (twice u q))

#print axioms inside_pot
#print axioms ratio
end
end SigmaLogarithm
