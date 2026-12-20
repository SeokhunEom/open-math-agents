import SigmaFoamTrace

/-! On a varying subpower interval the initial listed polynomial and a single subpower label suffice for every actual transition. -/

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

theorem project (s : Seed l a) (g : Dash u V m) (v : Small u V plain J)
    (b : ∀ᶠ i in u,(J i).natDegree≤ k)
    (z : ∀ᶠ i in u,eval (a i:ℤ) (J i)=Y i 0)
    (h : ∀ᶠ i in u,Segment (V i) (m i) (Y i)) (p : Dash u V y) :
    ∃ C : ℕ → ℤ,Small u V plain C ∧ ∀ᶠ i in u,Trace (C i) (J i) (a i) (Y i) k (m i) (y i) := by
  choose E e t using fun i => closest (J i) (a i)
  have j := node_small v b e
  obtain ⟨C,c,d⟩ := center s j g
  let D i := (gap (a i) (E i):ℝ)-2
  have w : ∀ᶠ i in u,Ready (J i) (a i) (Y i 0) k (D i) := by
    filter_upwards [b,z,h] with i u₀ r q
    have n : J i≠0 := by
      intro f
      rw [f,eval_zero] at r
      have m₀ := SigmaWave.positive (q 0 (Nat.zero_le _)).2
      omega
    exact ⟨r,u₀,disk n (t i)⟩
  have f := window s g v c w d h
  refine ⟨C,c,?_⟩
  filter_upwards [w,d,f,far s j (p.add (margin_short l g) l)] with i r j₀ r₀ t₀
  apply trace r j₀ _ r₀
  unfold D
  have z₀ : (y i:ℝ)+ (3*(m i+1:ℝ)+2) < (gap (a i) (E i):ℝ) := by
    simp only [Pi.add_apply,margin] at t₀
    exact_mod_cast t₀
  linarith

#print axioms project
end
end SigmaFoam
