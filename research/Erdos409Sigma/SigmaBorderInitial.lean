import SigmaBorderTransverse

/-! Transversality separates the two primes. Division by a unit at the outgoing prime preserves exact prime divisibility. -/

namespace SigmaBorder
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
open SigmaCombine (triple ok)
open SigmaOrbit (boundedHeight)
variable {α β γ : ℝ} {f g h : U u}
open SigmaPlace (invertible nat_place oust)
variable {A₀ A₁ A₂ A₃ : U u}

lemma Extension.distinct (v : Extension a q r b z c P Q) :
    (variableAt u q)⁻¹∈place u r := by
  have g : variableAt u q≠variableAt u r := by
    intro k
    apply v.transverse
    rw [rel,←k,show P (variableAt u q)=0 from v.basis.2.1,mul_zero,zero_div]
    exact zero_mem _
  have e : ∀ᶠ i in u,q i≠r i := by
    apply Ultrafilter.eventually_not.mpr
    intro n
    apply g
    exact mk_eq_mk.mpr (n.mono fun _ h => congrArg Nat.cast h)
  apply SigmaPlace.nat_inverse _ (v.step.mono fun _ h => h.src.qp.pos)
  filter_upwards [v.step,e] with i h k
  exact (Nat.coprime_primes h.dst.qp h.src.qp).mpr (Ne.symm k)

lemma peel (l : Tendsto N u atTop) (p : ∀ᶠ i in u,(r i).Prime)
    (h : ∀ᶠ i in u,N i≤r i) (e : x∈regular l) (k : x*y/variableAt u r∈regular l)
    (v : y⁻¹∈place u r) (n : y≠0) : x/variableAt u r∈regular l := by
  apply divide_reg p e
  convert mul_mem (enter l p h k) v using 1
  field_simp

lemma peel_twice (l : Tendsto N u atTop) (p : ∀ᶠ i in u,(r i).Prime)
    (h : ∀ᶠ i in u,N i≤r i) (e : x∈regular l) (k : x*y/variableAt u r^2∈regular l)
    (v : y⁻¹∈place u r) (n : y≠0) : x/variableAt u r^2∈regular l := by
  have w : x*y/variableAt u r∈regular l := by
    convert mul_mem k (nat_mem l r) using 1
    change _=_*variableAt u r
    field_simp [prime_nz p]
  rw [sq,←div_div]
  apply peel l p h (peel l p h e w v n) _ v n
  rwa [div_mul_eq_mul_div,div_div,←sq]

#print axioms Extension.distinct
#print axioms peel
#print axioms peel_twice
end
end SigmaBorder
