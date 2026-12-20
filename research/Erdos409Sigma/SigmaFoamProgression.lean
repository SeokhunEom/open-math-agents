import SigmaFoamProject

/-! One integral value gives an integral polynomial after substitution on its denominator residue class. -/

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

lemma progression {f : ℚ[X]} (p : 0< d) (h : Whole (C (d:ℚ)*f))
    (e : eval (t:ℚ) f=(n:ℚ)) : Whole (within f (t%d) d) := by
  obtain ⟨A,g⟩ := h
  have y : SigmaLattice.Represents A d f := g
  have a : (d:ℤ)∣A.eval (t:ℤ) := by
    rw [y.eval (x:=(n:ℤ)) (by simpa using e)]
    exact dvd_mul_right .. 
  have m : (d:ℤ)∣((t%d:ℕ):ℤ)-t := by
    apply dvd_sub_comm.mpr
    exact ⟨((t/d:ℕ):ℤ),sub_eq_iff_eq_add.mpr
      (by exact_mod_cast (Nat.div_add_mod t d).symm)⟩
  obtain ⟨G,k⟩ := X_sub_C_dvd_sub_C_eval (p:=A) (a:=(t:ℤ))
  apply within_whole p y
  apply SigmaLattice.restore a k m (dvd_refl _)
  rw [mul_comp,C_comp]
  exact dvd_mul_right ..

#print axioms progression
end
end SigmaFoam
