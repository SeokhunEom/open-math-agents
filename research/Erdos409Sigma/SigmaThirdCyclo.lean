import SigmaBorderUnique

/-! Cost of the inverse cyclotomic value at the first base and repeated operation in that direction. -/

namespace SigmaThird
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}
open SigmaPlace (place mem_place prime_nz clear_mk)
open SigmaSharp (belongs)
open SigmaTables (Partial)
open Polynomial
variable {P Q : Partial l} {s : U u} {F : IntermediateField (constants l) (U u)}
open SigmaPlace (tangent fall_table no_inverse fall_mem)
open SigmaTables (bounded)
open SigmaTables (jac)
open SigmaSharp (source_mem zero_partials coordinates den_le_height log_abs num_nonneg price)
open SigmaGenericPair (pair)
open SigmaLocalization (fractions)
open ArithmeticJacobian SigmaSum
open SigmaExcess (split_height den_eq)
variable {δ η : ℝ} {P₁ Q₁ : Partial l}
open SigmaSharp (factor area derivatives output components cancel divide_num)
open SigmaThreeMin (Step)
variable {M T : ℕ → ℕ}
variable {G : IntermediateField (constants l) (U u)}
open SigmaBand (margin)
variable {X Y D H : U u}
open SigmaPackBox (Low Fit width controlled)
open SigmaJoint (rel scalar)
open SigmaCombine (Budget both debt)
open SigmaCorrespondence (phi)
variable {B K : ℕ → ℕ} {k : ℕ} {ε : ℝ}

open SigmaBorder (High Scale subpower Order phi_nz base_reg enter 
    no_phi high_nat scale_base frozen_div frozen_phi budget_height level)
variable {α β γ : ℝ} {f g h : U u} {R D₁ D₂ : Partial l} {n : ℕ}

lemma cyclo_cost (h : Scale u N 1 (variableAt u q))
    (l : Tendsto N u atTop) :
    ∀ᶠ i in u,SigmaDenominators.cost (((phi (variableAt u q))⁻¹).rep i)≤3*rate N i := by
  let b := SigmaThreeMin.phi ∘ q
  have t : variableAt u b=phi (variableAt u q) := SigmaTwoPartials.phi_lift ..
  have e := h.phi l 3 (by norm_num)
  rw [←t] at e ⊢
  have f := eventually_rep_mk u (fun i => (b i:ℚ))⁻¹
  rw [mk_inv] at f
  filter_upwards [e,f,eventually_rep_mk u (fun i => (b i:ℚ))] with i k v w
  change (variableAt u b).rep i=(b i:ℚ) at w
  change ((variableAt u b)⁻¹).rep i=(b i:ℚ)⁻¹ at v
  rw [w,Rat.cast_natCast] at k
  rw [v,SigmaDenominators.cost,Rat.inv_natCast_den_of_pos (by simp [b,SigmaThreeMin.phi])]
  exact k

lemma phi_der (Q : Partial l) (v : Q x=1) : Q (phi x)=2*x+1 := by
  rw [SigmaCorrespondence.phi,sq,map_add,map_add,Derivation.leibniz,v,Derivation.map_one_eq_zero]
  simp only [smul_eq_mul]
  ring

lemma divided (l : Tendsto N u atTop) (h : 3*x∈regular l) : x∈regular l := by
  have n : (3:U u)∈Base l := by simp
  simpa only [inv_mul_cancel_left₀ (by norm_num : (3:U u)≠0)] using
    mul_mem (base_reg (inv_mem n)) h

#print axioms cyclo_cost
#print axioms phi_der
#print axioms divided
end
end SigmaThird
