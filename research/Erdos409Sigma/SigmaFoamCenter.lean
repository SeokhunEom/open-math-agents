import SigmaFoamFar
import SigmaFoamGuard

/-! Choose an integer fixing every sign in a given subpower run using only a subpower-size list. -/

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

def margin (m : ℕ) := 3*(m+1)+2

lemma margin_short (l : Tendsto V u atTop) (g : Dash u V m) :
    Dash u V (fun i => margin (m i)) :=
  ((SigmaRange.const l 3).mul (g.succ l)).add (SigmaRange.const l 2) l

lemma margin_le
    (c : gap t w+margin n=gap t v) :
    |(t:ℝ)-w|+3*(n+1:ℝ)≤(gap t v:ℝ)-2 := by
  rw [←gap_eq,←c]
  unfold margin
  push_cast
  linarith

lemma center (s : Seed l a) (h : Small u V plain E) (m₀ : Dash u V m) :
    ∃ C : ℕ → ℤ,Small u V plain C ∧ ∀ᶠ i in u,
      |(a i:ℝ)-C i|+3*(m i+1:ℝ)≤(gap (a i) (E i):ℝ)-2 := by
  have y := margin_short l m₀
  have f := far s h y
  have e := h.pair (y.small l)
  by_cases v : ∀ᶠ i in u,E i≤(a i:ℤ)
  · refine ⟨_,e.map (fun p => p.1+(p.2:ℤ)),?_⟩
    filter_upwards [v,f] with i p q
    apply margin_le
    unfold gap at *
    omega
  refine ⟨_,e.map (fun p => p.1-(p.2:ℤ)),?_⟩
  filter_upwards [Ultrafilter.eventually_not.mpr v,f] with i p q
  apply margin_le
  unfold gap at *
  omega

#print axioms margin
#print axioms margin_short
#print axioms margin_le
#print axioms center
end
end SigmaFoam
