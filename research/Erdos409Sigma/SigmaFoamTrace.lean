import SigmaFoamCenter

/-! A trace records the three integral factors, the computed successor and a disk of any prescribed subpower radius. -/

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

structure Trace (w : ℤ) (I : ℤ[X]) (t : ℕ) (X : ℕ → ℕ) (k m L : ℕ) : Prop where
  state : ∀ j≤ m+1,Ready (path w I j) t (X j) k L
  factor : ∀ j≤ m,∃ A Q R,Actual t A Q R ∧ SigmaTide.Plan w A Q R ∧
    input A Q R=path w I j ∧ output A Q R=path w I (j+1)

lemma trace {X : ℕ → ℕ} (h : Ready I t (X 0) k ρ)
    (d : |(t:ℝ)-w|+3*(n+1:ℝ)≤ρ) (b : (L:ℝ)+3*(n+1:ℝ)≤ρ)
    (g : ∀ j≤ n,Link (path w I j) t (X j) (X (j+1))) : Trace w I t X k n L := by
  have r (j) (e : j≤ n+1) : Ready (path w I j) t (X j) k (ρ-3*j) := by
    have u : (j:ℝ)≤ n+1 := by exact_mod_cast e
    exact follow (X:=X) h j (by linarith) fun i f => g _ (by omega)
  constructor
  · intro j e
    have y := r j e
    refine ⟨y.value,y.small,fun z v => y.safe z ?_⟩
    linarith [show (j:ℝ)≤ n+1 by exact_mod_cast e]
  intro j e
  have y := (r j (by omega)).safe
  obtain ⟨_,A,Q,R,a,v,_⟩ := g j e
  rw [←v] at y
  have m : Safe (input A Q R) (t:ℤ) (ρ-3*j) := by simpa using y
  have f : (j:ℝ)≤ n := by exact_mod_cast e
  have p := a.plan (u:=w) m (by linarith [abs_nonneg ((t:ℝ)-w)])
    (by push_cast;linarith)
  exact ⟨_,_,_,a,p,v,by rw [path_succ,←v,p.step_eq]⟩

#print axioms Trace
#print axioms trace
end
end SigmaFoam
