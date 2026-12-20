import SigmaFoamClear

/-! A degree bound in the ultrapower gives an eventual coefficientwise degree bound on any fixed-degree representatives. -/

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

lemma Represents.degree (e : Represents f F) (h : f.natDegree≤ k) :
    ∀ᶠ i in u,(F i).natDegree≤ k := by
  obtain ⟨d,b⟩ := e.1
  have z : ∀ᶠ i in u,∀ j∈range d,k< j → (F i).coeff j=0 := by
    rw [eventually_all_finset]
    intro j _
    by_cases q : k< j
    · have g : liftQ u (fun i => (F i).coeff j)=0 := by
        rw [e.2,coeff,coeff_eq_zero_of_natDegree_lt (h.trans_lt q),map_zero]
      exact (mk_eq_zero.mp g).mono fun _ t _ => t
    exact .of_forall fun _ t => (q t).elim
  filter_upwards [z] with i t
  by_contra! v
  have w := t _ (mem_range.mpr (b i)) v
  exact (leadingCoeff_ne_zero.mpr (show F i≠0 from fun h => by rw [h,natDegree_zero] at v;omega)) w

#print axioms Represents.degree
end
end SigmaFoam
