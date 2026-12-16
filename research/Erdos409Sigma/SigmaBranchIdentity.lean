import SigmaBranchVanish

/-! A linear dependence of the two cofactors forces a critical point after specialization. -/

namespace SigmaBranch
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

lemma zeroAt.add (a : zeroAt u z x) (b : zeroAt u z y) : zeroAt u z (x+y) := by
  obtain ⟨m,s,rfl⟩ := a
  obtain ⟨n,t,rfl⟩ := b
  exact ⟨_,add_mem s t,(mul_add ..).symm⟩

lemma zeroAt.sub (a : zeroAt u z x) (b : zeroAt u z y) : zeroAt u z (x-y) := by
  obtain ⟨m,s,rfl⟩ := a
  obtain ⟨n,t,rfl⟩ := b
  exact ⟨_,sub_mem s t,(mul_sub ..).symm⟩

lemma zeroAt.mul (a : zeroAt u z x) (b : y∈place u z) : zeroAt u z (y*x) := by
  obtain ⟨m,s,rfl⟩ := a
  exact ⟨_,mul_mem b s,mul_left_comm ..⟩

lemma zeroAt.evaluate (e : Window b r z c P₁ Q₁)
    (h : zeroAt u z (D (variableAt u r))) (p : Polynomial (constants l)) :
    zeroAt u z (D (aeval (variableAt u r) p)) := by
  rw [Derivation.map_aeval,smul_eq_mul]
  exact h.mul (e.ring (table_eval l r _))

lemma necessary (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (v : constants l) (t w : Polynomial (constants l))
    (x : variableAt u b = (v:U u)*(variableAt u a+1)+
      aeval (variableAt u r) t*variableAt u q+aeval (variableAt u r) w) :
    zeroAt u z (aeval (variableAt u r) t*Φ (variableAt u q)-
       (v:U u)*(variableAt u a+1)*(2*variableAt u q+1)) := by
  obtain ⟨p,m⟩ := vanish f e
  have k := (m.sub (p.evaluate e w)).sub ((p.evaluate e t).mul (nat_place u z q))
  have y : flow a q P Q (v:U u)=0 := (flow a q P Q).map_algebraMap v
  rw [x] at k
  simp only [map_add,Derivation.leibniz,smul_eq_mul,y,Derivation.map_one_eq_zero,
    flow_a f,flow_q f] at k
  convert k using 1
  ring

#print axioms zeroAt.evaluate
#print axioms necessary
end
end SigmaBranch
