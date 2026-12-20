import SigmaThirdSplit

/-! Extract a third prime from the next transition. -/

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
variable {α β γ : ℝ} {f g : U u} {R D₁ D₂ : Partial l} {n : ℕ}

variable (v : Slice q b r z c P Q G)
include v

variable (nxt : ∀ᶠ i in u,Step (N i) (z i) (c i) (M i) (T i))
    (mm : variableAt u M∈G) (mt : variableAt u T∈G)
include nxt mm mt

lemma Slice.second :
    cut P Q q z (variableAt u c) (variableAt u z)/variableAt u M∈regular l := by
  have p := nxt.mono fun _ i => i.dst.qp
  have j : (phi (variableAt u z))⁻¹∈place u M := by
    have i : variableAt u (SigmaThreeMin.phi ∘ z)=phi (variableAt u z) :=
      SigmaTwoPartials.phi_lift ..
    rw [←i]
    exact SigmaPlace.nat_inverse (nxt.mono fun _ i => i.unit_b.2.symm)
      (.of_forall fun _ => by simp [SigmaThreeMin.phi])
  refine SigmaBorder.peel l p (nxt.mono fun _ i => i.dst.lq.le)
    (v.reg _ v.mc _ v.mz (nat_mem l c) (nat_mem l z)) ?_ j (no_phi _)
  have e := chain_rule _ nxt (diag P Q q z (variableAt u z))
  rw [along,along,along] at e
  rw [e,mul_div_cancel_left₀ _ (prime_nz p)]
  exact add_mem (mul_mem (nat_mem l M) (v.reg _ mt _ v.mz (nat_mem l T) (nat_mem l z)))
    (mul_mem (mul_mem (by simp : (2:U u)∈regular l) (nat_mem l T))
      (v.reg _ mm _ v.mz (nat_mem l M) (nat_mem l z)))

#print axioms Slice.second
end
end SigmaThird
