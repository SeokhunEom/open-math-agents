import SigmaFractionalCancellation
import SigmaRelativeAreaAlternative

/-! For each test window choose an integral representative sharing the primary budget with its relative area. -/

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
variable {f} (e : Other f x y t)
include e

lemma Other.first (p : 0 ≤ η) (k : η < δ) :
    ∃ c ∈ constants l,∃ M : ℕ → ℕ,y=c*variableAt u M ∧
      ∀ᶠ i in u,0 < M i ∧ log (M i * (((variableAt u M*f.ratio g).rep i).den) : ℕ) ≤ δ*rate N i := by
  obtain ⟨D,w,a,b,h⟩ := f.budget f g p k e.xL e.yL e.xT e.yT
  have u₀ : variableAt u D*f.ratio f∈ringAt l := by
    rw [f.one,mul_one]; exact SigmaTables.includes (nat_mem l _)
  have r := e.divisor f u₀ a b
  rw [f.one,mul_one] at r
  have n : y≠0 := fun z => e.var (z.symm ▸ zero_mem _)
  obtain ⟨M,T,v,i,j⟩ := SigmaAlternate.split r e.yT (div_mul_cancel₀ _ n)
  have g₀ := signed u y
  dsimp only at g₀
  rw [←j,mul_div_right_comm] at g₀
  have s : variableAt u T/variableAt u (fun i => (y.rep i).den) ∈ constants l :=
    div_mem (constant l v) (constant l e.yT)
  obtain ⟨c,s₀,a₀⟩ : ∃ c ∈ constants l,y=c*variableAt u M := by
    rcases g₀ with w|w
    · exact ⟨_,s,w⟩
    exact ⟨_,neg_mem s,by rwa [neg_mul]⟩
  refine ⟨_,s₀,M,a₀,?_⟩
  have m : variableAt u M≠0 := right_ne_zero_of_mul (a₀ ▸ n : c*variableAt u M≠0)
  have z := mk_rep (variableAt u M*f.ratio g)
  conv_rhs at z => rw [←mk_rep (f.ratio g),variableAt,←map_mul]
  filter_upwards [w,i,h,mk_ne_zero.mp m,mk_eq_mk.mp z] with i a b c d z₀
  rw [z₀,Pi.mul_apply]
  have t : 0 < M i := Nat.pos_of_ne_zero fun h => d (by simp [h])
  exact ⟨t,(log_le_nat (mul_pos t (Rat.den_pos _))
    (SigmaFractional.clear a.1 b c)).trans a.2⟩

#print axioms Other.first
end
end SigmaRelativeArea
