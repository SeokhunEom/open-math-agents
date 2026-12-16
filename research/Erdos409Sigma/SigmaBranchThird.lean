import SigmaBranchSubring

/-! Control the Jacobians of the second pair at the third square prime. -/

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

lemma clear_third (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁) (s : x∈belongs l a q) (t : y∈belongs l a q)
    (hx : x∈regular l) (hy : y∈regular l) :
    jac P Q (variableAt u r) x y ∈ place u z := by
  by_cases g : jac P Q (variableAt u r) x y=0
  · rw [g];exact zero_mem _
  have est := (components f.step f.many f.free f.basis (mem_acl.mp s) (mem_acl.mp t)
    hx hy rfl g).1 (1/6) (by norm_num)
  apply mem_place.mpr
  filter_upwards [est,e.step,f.room,(rate_top l).eventually (eventually_gt_atTop 0)]
    with i p h k v
  apply h.dst.qp.coprime_iff_not_dvd.mpr
  intro d
  have m := log_le_nat h.src.scale (h.dst.lq.le.trans (Nat.le_of_dvd (Rat.den_pos _) d))
  unfold rate at p k v
  linarith only [p,k,v,m]

lemma contains (f : Window a q r b P Q) :
    belongs l b r ≤ belongs l a q := by
  have t := acl_mono (under f.output f.next)
  rw [belongs,acl_acl] at t
  exact t

lemma change (e : ∀ᶠ i in u,Step (N i) (r i) (b i) (z i) (c i)) :
    variableAt u (SigmaThreeMin.phi ∘ r) * factor P Q r b z =
      variableAt u z * area P Q r c r + (2*variableAt u c)*area P Q r z r := by
  have n : variableAt u z≠0 := prime_nz (e.mono fun _ h => h.dst.qp)
  have m : variableAt u z * factor P Q r b z = area P Q r b r :=
    mul_div_cancel₀ _ n
  apply mul_left_cancel₀ n
  rw [mul_left_comm,m,SigmaTwoPartials.phi_lift]
  have p := congrArg P (SigmaBracketBound.step e)
  have q' := congrArg Q (SigmaBracketBound.step e)
  simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero] at p q'
  unfold area jac
  linear_combination (variableAt u r)*(P (variableAt u r))*q' -
    (variableAt u r)*(Q (variableAt u r))*p

#print axioms clear_third
#print axioms contains
#print axioms change
end
end SigmaBranch
