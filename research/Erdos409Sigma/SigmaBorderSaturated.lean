import SigmaBorderRegular

/-! Saturation forces both prime cofactors to have exponent two. -/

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

lemma Window.large (v : Window a q r b P Q)
    (s : ok l a q x) (t : ok l a q y)
    (f : Full u N (jac P Q (variableAt u r) x y)) :
    High u N 2 (variableAt u a) ∧ High u N 2 (variableAt u b) := by
  have j := (components v.step v.many v.free v.basis (mem_acl.mp s.1)
    (mem_acl.mp t.1) s.2 t.2 rfl (big f)).1
  obtain ⟨w,z⟩ := v.critical s t f
  have e (δ : ℝ) (k : δ<2) : ∀ᶠ i in u,δ*rate N i≤rate a i ∧ δ*rate N i≤rate b i := by
    have p : 0<(2-δ)/4 := by linarith only [k]
    have d : 1<1+(2-δ)/4 := by linarith only [p]
    filter_upwards [f.lower (show 1-(2-δ)/4<1 by linarith only [p]),j _ p,w _ d,z _ d,
      v.lower] with i h a₀ b₀ c₀ g
    change rate q i≤_ at b₀
    change rate r i≤_ at c₀
    unfold debt at h
    constructor <;> linarith only [h,a₀,b₀,c₀,g.1,g.2.1,g.2.2]
  constructor
  · intro d h
    filter_upwards [e _ h,eventually_rep_mk u (fun i => (a i:ℚ))] with i t j
    change (variableAt u a).rep i=(a i:ℚ) at j
    rw [j,Rat.cast_natCast]
    exact t.1
  intro d h
  filter_upwards [e _ h,eventually_rep_mk u (fun i => (b i:ℚ))] with i t j
  change (variableAt u b).rep i=(b i:ℚ) at j
  rw [j,Rat.cast_natCast]
  exact t.2

#print axioms Window.large
end
end SigmaBorder
