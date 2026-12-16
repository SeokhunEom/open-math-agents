import SigmaSurfaceDegreeSlope

/-! Eighteen small layers give a polynomial witness along every integer direction. -/

namespace SigmaSurfaceDegree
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
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaCell (Budget Framed Scale plus rem quot)
open SigmaLinear (residue reduce_pair Batch)
variable {b z d₀ : ℕ → ℕ}
open SigmaSharp (near)
variable {M : ℕ}
variable {R S : ℕ → ℕ → Prop}
open SigmaTables (Partial)
open SigmaSharp (Walk belongs)
open SigmaGenericPair (pair)
variable {P Q : Partial l} {A T : ℕ → ℕ → ℕ}
set_option exponentiation.threshold 1100
open SigmaCertificates (base height_bound)
open SigmaPlaneDet (columns Room room)
variable {L : Fin 18 → ℕ → ℕ}
open SigmaTilt (entry Form put Plane inflate)
variable {F : Subfield (U u)}

lemma tall (l : Tendsto N u atTop) (hr : near u N r) :
    ∃ d : ℕ, ∀ᶠ i in u,∀ j,levels r j i ≤ base (N i)^d := by
  refine ⟨1050*17,?_⟩
  filter_upwards [height_bound l hr,
    (SigmaCertificates.grows.comp l).eventually (eventually_ge_atTop 1)] with i b e
  intro j
  rw [pow_mul]
  exact (Nat.pow_le_pow_left b j.val).trans
    (Nat.pow_le_pow_right (Nat.one_le_pow 1050 _ e) (by omega))

theorem direction (g : Room l a q) (hr : near u N r) (h : variableAt u r ∈ belongs l a q)
    (s : Bool → ℕ) :
    ∃ p : Form (constants l),p≠0 ∧ p.natDegree ≤ 17 ∧
      put (algebraMap (constants l) (U u))
        (fun b => pair u a q b+algebraMap (constants l) (U u) (s b)*variableAt u r)
        (variableAt u r) p=0 := by
  obtain ⟨d,t⟩ := tall l hr
  have x : variableAt u (shear a r (s true))∈belongs l a q := by
    rw [shear_value]
    exact add_mem (SigmaSharp.source_mem l a q true) (mul_mem (IntermediateField.natCast_mem _ _) h)
  have y : variableAt u (shear q r (s false))∈belongs l a q := by
    rw [shear_value]
    exact add_mem (SigmaSharp.source_mem l a q false) (mul_mem (IntermediateField.natCast_mem _ _) h)
  have v (j : Fin 18) : variableAt u (levels r j)∈belongs l a q := by
    rw [levels_value]
    exact pow_mem h _
  have e := layers g x y v (shear_bound l g.1 hr _) (shear_bound l g.2.1 hr _) t
  apply SigmaTilt.equation (m:=d+1)
  convert! e using 2
  funext i
  simp [array,SigmaTilt.entry,levels_value,shear_value,pair]

#print axioms tall
#print axioms direction
end
end SigmaSurfaceDegree
