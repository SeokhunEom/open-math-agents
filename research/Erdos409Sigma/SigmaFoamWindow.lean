import SigmaFoamBounded

/-! One listed polynomial and one integer fixing the signs recover every step over a varying subpower horizon. -/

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

def Segment (V m : ℕ) (X : ℕ → ℕ) :=
  ∀ j≤ m,Rough V (X j) ∧ Possible V (X j) (X (j+1))

theorem window (s : Seed l a) (g : Dash u V m) (v : Small u V plain J)
    (c : Small u V plain C₀) (e : ∀ᶠ i in u,Ready (J i) (a i) (Y i 0) k (R₀ i))
    (p : ∀ᶠ i in u,|(a i:ℝ)-C₀ i|+3*(m i+1:ℝ)≤ R₀ i)
    (h : ∀ᶠ i in u,Segment (V i) (m i) (Y i)) :
    ∀ᶠ i in u,∀ j≤ m i,Link (path (C₀ i) (J i) j) (a i) (Y i j) (Y i (j+1)) := by
  apply bounded g
  intro j b prev
  have t : ∀ᶠ i in u,Ready (path (C₀ i) (J i) (j i)) (a i) (Y i (j i)) k (R₀ i-3*j i) := by
    filter_upwards [e,p,b,prev] with i r w z y
    exact follow (X:=Y i) r _ (by linarith [show (j i:ℝ)≤ m i by exact_mod_cast z]) y
  have q := family_int (path_small l v c (g.mono b)) (t.mono fun _ f => f.small)
    (t.mono fun _ f => f.value)
  exact link s q ((h.and b).mono fun i f => (f.1 _ f.2).1)
    ((h.and b).mono fun i f => (f.1 _ f.2).2)

#print axioms Segment
#print axioms window
end
end SigmaFoam
