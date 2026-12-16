import SigmaBranchCubics
import SigmaRecoverReduction

/-! The obstruction is nonzero on the sample but its reduction vanishes at the next prime. -/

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

lemma exclude (p : ∀ᶠ i in u,0<b i) (t : ∀ᶠ i in u,0<r i) (w : U u) :
    check (variableAt u b*variableAt u r^2) w ≠ 0 := by
  let B := fun i => (b i:ℚ)
  let R := fun i => (r i:ℚ)
  have m : liftQ u (check (B*R^2) w.rep)≠0 := by
    apply mk_ne_zero.mpr
    filter_upwards [p,t] with i s f
    change check ((b i:ℚ)*(r i:ℚ)^2) (w.rep i) ≠ 0
    refine check_ne ?_ (w.rep i)
    exact_mod_cast (show 1≤b i*r i^2 from Nat.succ_le_of_lt (by positivity))
  simp only [check,obstruction,lhs,rhs,map_add,map_pow,map_one,map_sub,map_ofNat,map_mul,mk_rep] at m
  exact m

lemma reduce {b r w : U u} (t : b∈place u z) (s : r∈place u z)
    (g : w∈place u z) (j : phi r≠0) (d : (phi r)⁻¹∈place u z)
    (m : zeroAt u z (eqn (b*r^2) r)) (n : zeroAt u z (slope (b*r^2) w r)) :
    zeroAt u z (check (b*r^2) w) := by
  let Z := (⟨variableAt u z,nat_place u z z⟩ : place u z)
  let R := (⟨r,s⟩ : place u z)
  let h := (⟨b,t⟩ : place u z)*R^2
  let W := (⟨w,g⟩ : place u z)
  have a : IsUnit (phi R) := by
    have e : phi R*(⟨_,d⟩ : place u z)=1 := Subtype.ext (mul_inv_cancel₀ j)
    exact ⟨⟨_,_,e,(mul_comm _ _).trans e⟩,rfl⟩
  obtain ⟨x,k,f⟩ := m
  obtain ⟨y,i,e⟩ := n
  obtain ⟨v,l⟩ := reduction (z:=Z) (h:=h) (w:=W) (r:=R)
    ⟨⟨x,k⟩,Subtype.ext f⟩ ⟨⟨y,i⟩,Subtype.ext e⟩ a
  exact ⟨_,v.property,congrArg Subtype.val l⟩

#print axioms exclude
#print axioms reduce
end
end SigmaRecover
