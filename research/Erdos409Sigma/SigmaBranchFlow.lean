import SigmaBranchThird

/-! The direction fixing the next state is integral after normalization at the third prime. -/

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

lemma factor_at (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁) :
    factor P Q r b z ∈ place u z := by
  have n : variableAt u (SigmaThreeMin.phi ∘ r)≠0 :=
    mk_ne_zero.mpr (.of_forall fun _ => Nat.cast_ne_zero.mpr (by simp [SigmaThreeMin.phi]))
  have g : (variableAt u (SigmaThreeMin.phi ∘ r))⁻¹∈place u z :=
    nat_inverse (e.step.mono fun _ h => h.unit_b.2.symm)
      (.of_forall fun _ => by simp [SigmaThreeMin.phi])
  have a₁ := clear_third f e (contains f e.output) f.next (nat_mem l c) (nat_mem l r)
  have a₂ := clear_third f e (contains f e.next) f.next (nat_mem l z) (nat_mem l r)
  have b₁ : (2 : U u)∈place u z := by simp
  have p := mul_mem g (add_mem (mul_mem (nat_place u z z) a₁) (mul_mem
    (mul_mem b₁ (nat_place u z c)) a₂))
  rw [←change (P:=P) (Q:=Q) e.step,inv_mul_cancel_left₀ n] at p
  exact p

def flow (a q : ℕ → ℕ) (P Q : Partial l) :=
  (Φ (variableAt u q)) • Q -
    ((variableAt u a+1)*(2*variableAt u q+1)) • P

lemma flow_a (f : Window a q r b P Q) : flow a q P Q (variableAt u a)=
    -((variableAt u a+1)*(2*variableAt u q+1)) := by
  simp only [flow,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,
    show Q (variableAt u a)=0 from f.basis.2.2.1,
    show P (variableAt u a)=1 from f.basis.1,mul_zero,mul_one,zero_sub]

lemma flow_q (f : Window a q r b P Q) : flow a q P Q (variableAt u q)=Φ (variableAt u q) := by
  simp only [flow,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,
    show Q (variableAt u q)=1 from f.basis.2.2.2,
    show P (variableAt u q)=0 from f.basis.2.1,mul_zero,mul_one,sub_zero]

#print axioms factor_at
#print axioms flow_a
#print axioms flow_q
end
end SigmaBranch
