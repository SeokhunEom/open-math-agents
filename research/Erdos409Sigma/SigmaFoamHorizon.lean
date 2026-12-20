import SigmaFoamState

/-! Induction up to a varying subpower horizon can be tested at a single possible first failure. -/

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

lemma horizon {E : ℕ → ℕ → Prop} (g : Dash u V m)
    (s : ∀ j : ℕ → ℕ,Dash u V j → (∀ᶠ i in u,∀ b< j i,E i b) → ∀ᶠ i in u,E i (j i)) :
    ∀ᶠ i in u,∀ b≤ m i,E i b := by
  by_contra n
  have b : ∀ᶠ i in u,∃ k,k≤ m i ∧ ¬E i k := by
    filter_upwards [Ultrafilter.eventually_not.mpr n] with i z
    push Not at z
    exact z
  have y : ∀ᶠ i in u,∃ k,k≤ m i ∧ ¬E i k ∧ ∀ j< k,E i j := by
    filter_upwards [b] with i h
    obtain ⟨l,v⟩ := Nat.find_spec h
    refine ⟨_,l,v,fun j e => by_contra fun d => ?_⟩
    exact Nat.find_min h e ⟨e.le.trans l,d⟩
  choose! j w using fun i (h : ∃ k,k≤ m i ∧ ¬E i k ∧ ∀ j< k,E i j) => h
  have t := s j (g.mono (y.mono fun i h => (w i h).1)) (y.mono fun i h => (w i h).2.2)
  obtain ⟨i,d,v⟩ := (y.and t).exists
  exact (w i d).2.1 v

#print axioms horizon
end
end SigmaFoam
