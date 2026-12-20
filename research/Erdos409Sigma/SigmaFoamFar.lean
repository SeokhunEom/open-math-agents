import SigmaFoamNodes

/-! The distance from the parameter to any listed integer dominates every subpower horizon. -/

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

lemma far (s : Seed l a) (v : Small u V plain E) (h : Dash u V m) :
    ∀ᶠ i in u,m i< gap (a i) (E i) := by
  by_contra n
  have w := h.mono (b:=fun i => gap (a i) (E i))
    ((Ultrafilter.eventually_not.mpr n).mono fun _ y => le_of_not_gt y)
  have p := v.pair (w.small l)
  have r : ∀ᶠ i in u,(a i:ℤ)=E i+(gap (a i) (E i):ℤ) ∨
      (a i:ℤ)=E i-(gap (a i) (E i):ℤ) := by
    filter_upwards with i
    unfold gap
    omega
  apply s.not_small
  rcases Ultrafilter.eventually_or.mp r with t|t
  · exact (p.map (fun x => (x.1+(x.2:ℤ)).toNat)).congr
      (t.mono fun i y => by change (E i+(gap (a i) (E i):ℤ)).toNat=a i;omega)
  exact (p.map (fun x => (x.1-(x.2:ℤ)).toNat)).congr
    (t.mono fun i y => by change (E i-(gap (a i) (E i):ℤ)).toNat=a i;omega)

#print axioms far
end
end SigmaFoam
