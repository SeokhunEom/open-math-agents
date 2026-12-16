import SigmaLogarithmUnit

/-! The first base is transcendental modulo the third over the table constants. -/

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
open SigmaJacobianPlane (coord eval_coord)
open SigmaDouble
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}

theorem avoid (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (k : Walk a q r b z c P Q) (m : Function.Commute P Q) (w : near u N q)
    (p : Polynomial (constants l)) (n : p≠0) :
    aeval (variableAt u q) p/variableAt u z ∉ place u z := by
  intro s
  by_cases h : p.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero h] at n s
    rw [aeval_C] at s
    have j : p.coeff 0≠0 := fun z => n (by rw [z,map_zero])
    have g : (p.coeff 0 : U u)≠0 := Subtype.coe_ne_coe.mpr j
    apply no_inverse e.prime
    change (p.coeff 0 : U u)/variableAt u z∈place u z at s
    simpa only [div_eq_mul_inv,inv_mul_cancel_left₀ g] using
      mul_mem (e.constant_inv (p.coeff 0).property) s
  exact avoid f e k m w (derivative p) (derivative_ne_zero.mpr h) (derive f e k m w p s)
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt h

theorem free (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (R i)) (d : Broad u N (start R A 0))
    (n : ∀ j≤2,narrow u N A R j) (p : Polynomial (constants l)) (h : p≠0) :
    aeval (variableAt u (atIndex R 0)) p/variableAt u (atIndex R 2)∉place u (atIndex R 2) := by
  have g := SigmaSharp.independent l s d (j:=0) (by decide) (n _ (by decide))
  have t := SigmaSharp.independent l s d (j:=1) (by decide) (n _ (by decide))
  obtain ⟨P,Q,f,m⟩ := SigmaTables.axes_exist g
  have k := walk s d g t (fun j p => (n j p).1) (fun j p => (n j p).2) f
  have y := SigmaRecover.district s n l
  obtain ⟨D,E,v⟩ := window l (y.mono fun _ a => SigmaBranch.first a) d
  obtain ⟨F,G,e⟩ := window l (SigmaBranch.second y) (forward s d 1 (by decide))
  exact avoid {v with basis:=f} e k m (n 0 (by decide)).2 p h

#print axioms avoid
#print axioms free
end
end SigmaLogarithm
