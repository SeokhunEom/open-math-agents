import SigmaFoamScale

/-! Choose one subpower common denominator for an entire bounded-degree polynomial over the table field. -/

namespace SigmaFoam
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaGale (Axis AtMost evaluates)
open SigmaDenominators (regular mem_regular nat_mem)
open SigmaHeavy (Rough)
open SigmaIntegralPaths (Whole Models)
open Polynomial
variable {u : Ultrafilter ℕ} {V a q r x b m y z : ℕ → ℕ} {l : Tendsto V u atTop}
variable {P : Derivation ℚ (U u) (U u)}
variable {f : Polynomial (constantField l)} {W : U u} {k n d : ℕ}
variable {F G H : ℕ → ℚ[X]} {J : ℕ → ℤ[X]}
open SigmaSail (Row Possible)
open SigmaTide (input output part geom Safe Actual step)
variable {A B D : ℕ → ℤ[X]} {c : ℕ → ℕ}
variable {I J₀ U₀ Q R : ℤ[X]} {L t n₀ c₀ b₀ q₀ r₀ y₀ z₀ : ℕ}
variable {w : ℤ} {ρ : ℝ}
open SigmaRange (Dash)
variable {Y : ℕ → ℕ → ℕ} {C₀ : ℕ → ℤ} {R₀ : ℕ → ℝ}
variable {E : ℕ → ℤ} {v : ℤ}
open SigmaIntegralPaths (within within_deg within_eval within_whole)
open SigmaDenominators (product product_pos product_small scaled)
variable {M p : ℕ → ℕ}

lemma common (s : Seed l a) (e : Represents f F) (h : aeval (N u a) f∈regular l) :
    ∃ M : ℕ → ℕ,Dash u V M ∧ (∀ i,0< M i) ∧
    ∀ᶠ i in u,Whole (C (M i:ℚ)*F i) := by
  obtain ⟨P,t⟩ := SigmaGale.axis_exists s
  obtain ⟨k,b⟩ := e.1
  let c (j : Fin k) := coeff f j.val
  have z : ∀ j,c j∈regular l := fun j => regular_coeff t h j.val
  refine ⟨product c,dash_product l c z,product_pos c,?_⟩
  have v : ∀ᶠ i in u,∀ j : Fin k,(F i).coeff j.val=(c j).rep i := by
    apply eventually_all.mpr
    intro j
    apply mk_eq_mk.mp
    exact (e.2 j.val).trans (mk_rep (c j)).symm
  filter_upwards [v] with i w
  apply clear_integer
  intro j
  rw [coeff_C_mul]
  by_cases p : j< k
  · rw [w ⟨j,p⟩]
    exact scaled c i ⟨j,p⟩
  rw [coeff_eq_zero_of_natDegree_lt ((b i).trans_le (le_of_not_gt p)),mul_zero]
  exact ⟨0,by simp⟩

#print axioms common
end
end SigmaFoam
