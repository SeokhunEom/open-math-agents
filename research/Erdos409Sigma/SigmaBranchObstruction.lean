import SigmaBranchIdentity

/-! The second cofactor cannot be affine in the first with constant slope and polynomial dependence on the two bases. -/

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

theorem obstruction (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (v : constants l) (t w : Polynomial (constants l)) :
    variableAt u b ≠ (v:U u)*(variableAt u a+1)+
      aeval (variableAt u r) t*variableAt u q+aeval (variableAt u r) w := by
  intro x
  obtain ⟨g,h,y⟩ := necessary f e v t w x
  apply e.avoid _ (not_zero v t w)
  rw [evaluation]
  exact reduce_test (nat_place u z a) (nat_place u z q) (nat_place u z b) (nat_place u z r)
    (nat_place u z c) (e.constant v.property) (e.ring (table_eval l r t))
    (e.ring (table_eval l r w)) h e.prime (SigmaBracketBound.step f.step)
    (SigmaBracketBound.step e.step) x y

lemma obstruction' (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    {d v : constants l} {t w : Polynomial (constants l)} (n : d≠0) :
    (d:U u)*variableAt u b + (v:U u)*variableAt u a +
      variableAt u q * aeval (variableAt u r) t+aeval (variableAt u r) w ≠ 0 := by
  intro k
  apply obstruction f e (-v/d) (-Polynomial.C d⁻¹*t) (Polynomial.C d⁻¹*(Polynomial.C v-w))
  have p : (d:U u)≠0 := Subtype.coe_ne_coe.mpr n
  simp only [map_mul,map_neg,map_sub,aeval_C,Subfield.coe_div,Subfield.coe_neg]
  change variableAt u b= -v.val/d.val*(variableAt u a+1)+
    -(d.val)⁻¹*aeval (variableAt u r) t*variableAt u q+
    (d.val)⁻¹*(v.val-aeval (variableAt u r) w)
  field_simp
  linear_combination k

#print axioms obstruction
#print axioms obstruction'
end
end SigmaBranch
