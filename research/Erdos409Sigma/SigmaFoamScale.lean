import SigmaFoamProject

/-! The product of any fixed finite family of regular denominators grows more slowly than every positive power of the level. -/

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

lemma dash_height (l : Tendsto V u atTop) (p : ∀ᶠ i in u,0< m i)
    (b : Tiny u (rate V) (fun i => height (m i:ℚ))) : Dash u V m := by
  intro d
  rcases d with _|d
  · simpa using l.eventually (eventually_ge_atTop 1)
  filter_upwards [b (1/((d:ℝ)+1)) (by positivity),p,l.eventually (eventually_gt_atTop 0)]
    with i f g v
  rw [log_nat g.ne',rate,div_mul_eq_mul_div,one_mul] at f
  have h : (m i:ℝ)^(d+1)≤ V i := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    exact (le_div_iff₀' (by positivity)).mp f
  exact_mod_cast h

lemma dash_product {I : Type} [Fintype I] (l : Tendsto V u atTop) (h : I → U u)
    (e : ∀ j,h j∈regular l) : Dash u V (product h) :=
  dash_height l (.of_forall (product_pos h)) (product_small l h e)

lemma clear_integer {f : ℚ[X]} (e : ∀ j,∃ z : ℤ,f.coeff j=(z:ℚ)) : Whole f := by
  apply SigmaTide.whole_of_den
  intro j
  obtain ⟨y,t⟩ := e j
  rw [t,Rat.den_intCast]

#print axioms dash_height
#print axioms dash_product
#print axioms clear_integer
end
end SigmaFoam
