import SigmaBorderPole
import SigmaBorderSaturated

/-! Consequences of a single Jacobian with pole at the outgoing prime. -/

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

variable (v : Window a q r b P Q)
include v

lemma Window.big_r : ∀ᶠ i in u,N i≤r i := v.step.mono fun _ k => k.dst.lq.le

lemma Window.pays (s : ok l a q x) (t : ok l a q y)
    (o : jac P Q (variableAt u r) x y∉place u r) (e : ok l a q f) (k : ok l a q g) :
    variableAt u r*jac P Q (variableAt u r) f g∈regular l := by
  refine pay l v.prime v.big_r o (v.joint s s e t k) ?_ ?_ ?_
  · exact .of_forall fun _ => (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  · exact .of_forall fun _ => Nat.dvd_lcm_right _ _
  exact .of_forall (SigmaCombine.triple_pos _ _ _)

lemma Window.pole (s : ok l a q x) (t : ok l a q y) :
    variableAt u r*jac P Q (variableAt u r) x y∈place u r := by
  by_cases o : jac P Q (variableAt u r) x y∈place u r
  · exact mul_mem (SigmaPlace.nat_place ..) o
  exact enter l v.prime v.big_r (v.pays s t o s t)

lemma Window.bq : ok l a q (variableAt u b) := ⟨v.output,nat_mem l b⟩
lemma Window.rq : ok l a q (variableAt u r) := ⟨v.next,nat_mem l r⟩

omit v in
lemma qb (l : Tendsto N u atTop) (a q : ℕ → ℕ) : ok l a q (variableAt u q) :=
  ⟨source_mem l a q false,nat_mem l q⟩

lemma Window.rel_jac (x : U u) :
    rel P r x=jac P Q (variableAt u r) x (variableAt u q) := by
  rw [jac,show Q (variableAt u q)=1 from v.basis.2.2.2,
    show P (variableAt u q)=0 from v.basis.2.1,mul_one,mul_zero,sub_zero,rel]

#print axioms Window.big_r
#print axioms Window.pays
#print axioms Window.pole
#print axioms Window.bq
#print axioms Window.rq
#print axioms qb
#print axioms Window.rel_jac
end
end SigmaBorder
