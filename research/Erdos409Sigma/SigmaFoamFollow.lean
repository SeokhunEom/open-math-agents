import SigmaFoamState

/-! Before the first failure the computed path has the prescribed values and loses at most three units of radius per step. -/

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

lemma follow {X : ℕ → ℕ} (h : Ready I t (X 0) k ρ) (j : ℕ)
    (l : |(t:ℝ)-w|+3*j≤ρ)
    (e : ∀ n< j,Link (path w I n) t (X n) (X (n+1))) :
    Ready (path w I j) t (X j) k (ρ-3*j) := by
  induction j with
  | zero => simpa only [path_zero,Nat.cast_zero,mul_zero,sub_zero] using h
  | succ j ih =>
    rw [Nat.cast_succ] at l
    have v := ih (by linarith) (fun n a => e n (by omega))
    rw [path_succ,Nat.cast_succ,show ρ-3*((j:ℝ)+1)=ρ-3*j-3 by ring]
    exact (e j (by omega)).next v (by linarith [abs_nonneg ((t:ℝ)-w)]) (by linarith)

#print axioms follow
end
end SigmaFoam
