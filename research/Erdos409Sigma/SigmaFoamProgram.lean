import SigmaFoamNormalize

/-! At a broad starting value algebraic over one near-linear integer, a single polynomial program covers every subpower horizon of allowed rough transitions. -/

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

def Moves (u : Ultrafilter ℕ) (V : ℕ → ℕ) (Y : ℕ → ℕ → ℕ)
    (k : ℕ) (q : ℕ → ℕ) (J : ℕ → ℤ[X]) :=
  ∀ m y : ℕ → ℕ,Dash u V m → Dash u V y → (∀ᶠ i in u,Segment (V i) (m i) (Y i)) →
    ∃ C : ℕ → ℤ,Small u V plain C ∧ ∀ᶠ i in u,Trace (C i) (J i) (q i) (Y i) k (m i) (y i)

theorem program (b₀ : Broad u V (fun i => Y i 0))
    (p : ∀ᶠ i in u,0< a i) (h : SigmaOrbit.boundedHeight l (rate V) (N u a))
    (z : N u (fun i => Y i 0)∈base l a) (d : AtMost l k (N u (fun i => Y i 0))) :
    ∃ D : ℕ → ℕ,Dash u V D ∧ (∀ i,0< D i) ∧ ∃ J,
      Start l (fun i => Y i 0) k (fun i => a i/D i) J ∧
      Moves u V Y k (fun i => a i/D i) J := by
  obtain ⟨D,g,o,J,v⟩ := normalize (SigmaGale.seed p h b₀ z) z d
  exact ⟨D,g,o,J,v,fun _ _ m y w => project v.seed m v.small v.deg v.value w y⟩

#print axioms Moves
#print axioms program
end
end SigmaFoam
