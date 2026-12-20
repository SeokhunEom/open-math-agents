import SigmaRelativeAreaPatch

/-! The representation by two area coordinates clears the prime without any denominator loss. -/

namespace SigmaRelativeArea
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
open SigmaPlace (Window place mem_place prime_nz clear_mk)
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
open SigmaJoint (rel scalar)
open SigmaCorrespondence (phi)
open SigmaTableFactor (signed constant)
variable {Y₀ : ℕ → ℕ}
open SigmaCombine (ok)
open SigmaBand (den_small)
variable {L : IntermediateField (constants l) (U u)}
variable (f g h : Patch L η)

lemma Patch.change :
    variableAt u (SigmaThreeMin.phi ∘ g.q) * f.ratio g =
      variableAt u g.r * f.J (variableAt u g.b) (variableAt u g.q) + (2*variableAt u g.b)*f.J (variableAt u g.r) (variableAt u g.q) := by
  apply mul_left_cancel₀ g.nz
  rw [mul_left_comm,f.multiply g,SigmaTwoPartials.phi_lift]
  have p := congrArg f.P (SigmaBracketBound.step g.window.step)
  have q' := congrArg f.Q (SigmaBracketBound.step g.window.step)
  simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero] at p q'
  unfold J jac
  linear_combination (variableAt u f.r)*(f.P (variableAt u g.q))*q' -
    (variableAt u f.r)*(f.Q (variableAt u g.q))*p

lemma Patch.represent :
    ∀ᶠ i in u,(g.r i:ℚ)*(f.ratio g).rep i=(f.J (variableAt u g.a) (variableAt u g.q)).rep i ∧
      ((SigmaThreeMin.phi (g.q i)):ℚ)*(f.ratio g).rep i =
        (g.r i:ℚ)*(f.J (variableAt u g.b) (variableAt u g.q)).rep i+(((2*g.b i:ℕ):ℚ))*(f.J (variableAt u g.r) (variableAt u g.q)).rep i := by
  have p := f.multiply g
  have e := f.change g
  rw [←mk_rep (f.ratio g),←mk_rep (f.J (variableAt u g.a) (variableAt u g.q))] at p
  rw [←mk_rep (f.ratio g),←mk_rep (f.J (variableAt u g.b) (variableAt u g.q)),←mk_rep (f.J (variableAt u g.r) (variableAt u g.q))] at e
  unfold variableAt at p e
  simp only [←map_ofNat (liftQ u),←map_mul,←map_add] at p e
  filter_upwards [mk_eq_mk.mp p,mk_eq_mk.mp e] with i pi gi
  push_cast
  exact ⟨pi,gi⟩


lemma Patch.no_loss :
    ∀ᶠ i in u,((f.ratio g).rep i).den=((f.J (variableAt u g.a) (variableAt u g.q)).rep i).den := by
  filter_upwards [f.represent g,g.window.step,
    den_small f.window (f.mem.mpr g.target) (f.mem.mpr g.base),
    den_small f.window (f.mem.mpr g.next) (f.mem.mpr g.base)] with i x t y w
  exact cancel x.1 x.2 t.dst.qp t.unit_b.2.symm (y.trans t.dst.lq) (w.trans t.dst.lq)

#print axioms Patch.change
#print axioms Patch.no_loss
end
end SigmaRelativeArea
